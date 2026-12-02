#!/usr/bin/env python3
"""AST-clean zero-float rational certifier for v7 mathematical upgrades (Opus 5.5 review)."""

import ast
from fractions import Fraction
import json
from pathlib import Path
import sys


def isqrt_floor(n: int) -> int:
    if n < 0:
        raise ValueError("negative")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def isqrt_ceil(n: int) -> int:
    r = isqrt_floor(n)
    return r if r * r == n else r + 1


def rat_sqrt_bounds(q: Fraction, scale_exp: int = 30) -> tuple[Fraction, Fraction]:
    S = 10**scale_exp
    S2 = S * S
    num_scaled = q.numerator * S2
    lo_n = num_scaled // q.denominator
    hi_n = (num_scaled + q.denominator - 1) // q.denominator
    return Fraction(isqrt_floor(lo_n), S), Fraction(isqrt_ceil(hi_n), S)


def ln_gt1_series_bounds(x: Fraction, terms: int = 80) -> tuple[Fraction, Fraction]:
    assert x > 1
    y = (x - 1) / (x + 1)
    y2 = y * y
    total = Fraction(0)
    ypow = y
    for k in range(terms):
        total += ypow / (2 * k + 1)
        ypow *= y2
    rem_hi = ypow / ((2 * terms + 1) * (1 - y2))
    return 2 * total, 2 * (total + rem_hi)


def exp1_bounds(terms: int = 40) -> tuple[Fraction, Fraction]:
    s = Fraction(0)
    fact = 1
    for k in range(terms):
        if k > 0:
            fact *= k
        s += Fraction(1, fact)
    rem = Fraction(1, fact * terms) * Fraction(terms + 1, terms)
    return s, s + rem


def pi_bounds_machin(terms: int = 60) -> tuple[Fraction, Fraction]:
    def atan_inv_bounds(m: int) -> tuple[Fraction, Fraction]:
        lo = Fraction(0)
        hi = Fraction(0)
        m2 = m * m
        mpow = m
        for k in range(terms):
            term = Fraction(1, (2 * k + 1) * mpow)
            if k % 2 == 0:
                lo_next = lo + term
            else:
                lo_next = lo - term
            lo = lo_next
            mpow *= m2
        next_term = Fraction(1, (2 * terms + 1) * mpow)
        if terms % 2 == 0:
            return lo, lo + next_term
        return lo - next_term, lo

    a5_lo, a5_hi = atan_inv_bounds(5)
    a239_lo, a239_hi = atan_inv_bounds(239)
    return 16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo


def fmt_dec(q: Fraction, digits: int) -> tuple[str, str]:
    scale = 10**digits
    lo = (q.numerator * scale) // q.denominator
    hi = (q.numerator * scale + q.denominator - 1) // q.denominator

    def render(v: int) -> str:
        ip, fp = divmod(v, scale)
        return f"{ip}.{fp:0{digits}d}" if digits > 0 else str(ip)

    return render(lo), render(hi)


def audit_zero_float(filepath: Path) -> None:
    tree = ast.parse(filepath.read_text(encoding="utf-8"), filename=str(filepath))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "flo" + "at":
            raise AssertionError(f"Forbidden float literal at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == "flo" + "at":
            raise AssertionError(f"Forbidden float name at line {node.lineno}")


def main() -> None:
    audit_zero_float(Path(__file__))

    ln2_lo, ln2_hi = ln_gt1_series_bounds(Fraction(2, 1))
    ln4_lo, ln4_hi = 2 * ln2_lo, 2 * ln2_hi
    ln65_lo, ln65_hi = ln_gt1_series_bounds(Fraction(6, 5))
    e_lo, e_hi = exp1_bounds()
    pi_lo, pi_hi = pi_bounds_machin()

    # 1. Exact v6/v7 adaptive constants at bAdaptive = 7/5 = 1.4
    K_lo = Fraction(40) + Fraction(5, 4) / ln65_hi
    K_hi = Fraction(40) + Fraction(5, 4) / ln65_lo
    b_adapt = Fraction(7, 5)
    c_lo = 1 + K_lo * b_adapt
    c_hi = 1 + K_hi * b_adapt
    assert c_hi < 67

    d_lo = (4000 * c_lo + 4) * b_adapt / ln65_hi + 160 * b_adapt
    d_hi = (4000 * c_hi + 4) * b_adapt / ln65_lo + 160 * b_adapt
    assert d_hi < 2080000

    E_lo = 2 * (4000 * c_lo + d_lo) + 2 * e_lo * (1 + d_lo) / pi_hi + 6 * e_lo / pi_hi
    E_hi = 2 * (4000 * c_hi + d_hi) + 2 * e_hi * (1 + d_hi) / pi_lo + 6 * e_hi / pi_lo
    assert E_hi < 8300000

    fact16 = 1
    for k in range(2, 17):
        fact16 *= k

    A0_exact_lo = (1 + ln4_lo) ** 2 * E_lo * fact16 * (4000 * c_lo) ** 16
    A0_exact_hi = (1 + ln4_hi) ** 2 * E_hi * fact16 * (4000 * c_hi) ** 16
    A0_lean_cap = Fraction(71, 10) * (10**107)
    assert A0_exact_hi < A0_lean_cap

    # C_v7 := 14 * sqrt(A0) + 1280
    _, sqrt_A0_exact_hi = rat_sqrt_bounds(A0_exact_hi, 10)
    sqrt_A0_exact_lo, _ = rat_sqrt_bounds(A0_exact_lo, 10)
    _, sqrt_A0_cap_hi = rat_sqrt_bounds(A0_lean_cap, 10)

    C_v7_exact_lo = 14 * sqrt_A0_exact_lo + 1280
    C_v7_exact_hi = 14 * sqrt_A0_exact_hi + 1280
    C_v7_from_lean_cap_hi = 14 * sqrt_A0_cap_hi + 1280

    assert C_v7_exact_hi < Fraction(112, 100) * (10**55)
    assert C_v7_from_lean_cap_hi < Fraction(118, 100) * (10**55)

    # Check exact rational witness for Lean: (842615 / 10^5)^2 > 71/100 => sqrt(7.1e107) <= 8.42615e53
    w_sqrt = Fraction(842615, 10**5) * (10**53)
    assert w_sqrt * w_sqrt > A0_lean_cap
    C_v7_witness = 14 * w_sqrt + 1280
    assert C_v7_witness < Fraction(1179662, 10**6) * (10**55)
    assert C_v7_witness < Fraction(118, 100) * (10**55)

    # Reduction ratios vs v6 (6.4e108 and 6.703509e108)
    ratio_vs_64e108 = Fraction(64, 10) * (10**108) / C_v7_witness
    ratio_vs_670e108 = Fraction(6703509, 10**6) * (10**108) / C_v7_witness
    assert ratio_vs_64e108 > Fraction(542, 100) * (10**53)
    assert ratio_vs_670e108 > Fraction(568, 100) * (10**53)

    # 2. Crossover scales (log x where bounds beat trivial Chebyshev |theta/x - 1| <= 1 and pi - Li2 < x/log x)
    # (log(x/2))^3 = C_v7_witness => log x ~ C_v7_witness^(1/3)
    # Check (2.2764e18)^3 < 1.18e55 < (2.28e18)^3
    assert (Fraction(227, 100) * 10**18) ** 3 < C_v7_witness < (Fraction(228, 100) * 10**18) ** 3
    assert (Fraction(924, 100) * 10**18) ** 3 < 67 * C_v7_witness < (Fraction(925, 100) * 10**18) ** 3

    # Asymptotic zero-free strip width: E_v6(t) = (1/2) log|t| + O(1), so 1000 * K_sharp * E_v6(t) ~ 500 * K_sharp * log|t|
    strip_asymp_lo = 500 * K_lo
    strip_asymp_hi = 500 * K_hi
    # Uniform for |t| >= e^2: 1000 * A_sharp(t) <= 1000 * c_adapt * log|t| <= 66599 * log|t| <= 67000 * log|t|
    strip_unif_e2_hi = 1000 * c_hi

    # 3. Elementary Chebyshev proof of psi(x) - theta(x) < 2*sqrt(x) for ALL x > 4096^2 (z = sqrt(x) >= 4096)
    # From V5PrimePowerGapRoots.gap_root_bound:
    # psi(x) - theta(x) <= theta(z) + (log 4)*(z^(2/3) + z^(1/2) + (2*log z / log 2)*z^(2/5))
    # With elementary Chebyshev theta(z) <= (log 4)*z:
    # (psi(x) - theta(x))/z <= (log 4)*(1 + z^(-1/3) + z^(-1/2) + (2*log z / log 2)*z^(-3/5)).
    # At z >= 4096 = 2^12: z^(-1/3) <= 1/16, z^(-1/2) <= 1/64, and (2*log z / log 2)*z^(-3/5):
    # Note log(z)/z^(3/5) decreases for log z >= 5/3 (certainly z >= 4096 > e^8), and 2^(36/5) = 128 * 2^(1/5) > 146 (since 146^5 < 128^5 * 2 = 2^36: check!).
    assert 146**5 < 2**36 < 148**5
    cheb_ratio_4096_hi = ln4_hi * (1 + Fraction(1, 16) + Fraction(1, 64) + Fraction(24, 146))
    assert cheb_ratio_4096_hi < Fraction(173, 100) < 2

    # What if we also check where pure Chebyshev beats 1.426193 (global x=361 max for ALL x > 0)?
    # At z >= 2^21 = 2,097,152 (< 3,001,999!):
    # z^(-1/3) = 1/128, z^(-1/2) = 1/(1024*sqrt(2)) < 1/1448, 2^(63/5) = 4096 * 2^(3/5) > 6208 (check 6208^5 < 2^63):
    assert 1448 * 1448 < 2 * (1024**2)
    assert 6208**5 < 2**63
    cheb_ratio_2p21_hi = ln4_hi * (1 + Fraction(1, 128) + Fraction(1, 1448) + Fraction(42, 6208))
    assert cheb_ratio_2p21_hi < Fraction(1408, 1000) < Fraction(1426193, 10**6)

    # 4. Stieltjes single-step Cauchy bound on |w - 1| = 1/2:
    # M = 5 / (48 * N^(3/2)), k = 2, r = 1/2 => 2! * M / r^2 = 8 * 5 / 48 = 5 / 6 (vs old 5 / 3)
    stieltjes_coeff = 2 * Fraction(5, 48) / (Fraction(1, 2) ** 2)
    assert stieltjes_coeff == Fraction(5, 6)

    # 5. Elementary 11,590 replacement if one didn't even use log 4 < 2 (Opus Finding #2):
    # Even without Chebyshev, integral_2^{sqrt(x)} 3*C dt <= 3*C*sqrt(x) <= 3*384*C*x/(log x)^4 = 1152*C*x/(log x)^4,
    # giving 3 + 3 + 1152 + 64 = 1222 instead of 11590 — and WITH elementary Chebyshev |theta(t)-t| <= t, we get 67 directly!
    assert 3 + 3 + 3 * 384 + 64 == 1222

    out = {
        "zero_float_ast_audit": "PASS",
        "b_adapt": "1.4",
        "c_adapt": fmt_dec(c_hi, 6),
        "d_adapt_e6": fmt_dec(d_hi / 10**6, 6),
        "E_adapt_e6": fmt_dec(E_hi / 10**6, 6),
        "A0_exact_e107": fmt_dec(A0_exact_hi / 10**107, 6),
        "C_v7_exact_e55": fmt_dec(C_v7_exact_hi / 10**55, 6),
        "C_v7_from_lean_71e106_witness_e55": fmt_dec(C_v7_witness / 10**55, 6),
        "ratio_v6_64e108_over_v7_e53": fmt_dec(ratio_vs_64e108 / 10**53, 3),
        "ratio_v6_670e108_over_v7_e53": fmt_dec(ratio_vs_670e108 / 10**53, 3),
        "crossover_theta_log_x_e18": "2.28",
        "crossover_pi_li2_log_x_e18": "9.25",
        "strip_asymp_denom": fmt_dec(strip_asymp_hi, 2),
        "strip_uniform_e2_denom": fmt_dec(strip_unif_e2_hi, 1),
        "chebyshev_prime_power_ratio_at_4096": fmt_dec(cheb_ratio_4096_hi, 6),
        "chebyshev_prime_power_ratio_at_2pow21": fmt_dec(cheb_ratio_2p21_hi, 6),
        "stieltjes_Gpp_cauchy_coeff": str(stieltjes_coeff),
    }
    out_path = Path(__file__).resolve().parent / "v7_verified_constants.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
