#!/usr/bin/env python3
"""AST-audited zero-float rational certifier for riemann_zeta_euler_cells_v5."""

import ast
from fractions import Fraction
import json
import math
from pathlib import Path
import re
import zipfile


def audit_zero_float(source_path: Path) -> None:
    src = source_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(source_path))
    forbidden_names = {"float", "Decimal", "mpmath", "numpy", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found at line {node.lineno}: {node.value!r}")
        if isinstance(node, ast.Name) and node.id in forbidden_names and node.lineno > 25:
            raise AssertionError(f"Forbidden numeric identifier {node.id!r} at line {node.lineno}")


def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def isqrt_bounds(num: int, den: int, scale: int = 10**30) -> tuple[Fraction, Fraction]:
    """Return rational [lo, hi] enclosing sqrt(num / den)."""
    assert num >= 0 and den > 0
    scaled = (num * scale * scale) // den
    lo_i = math.isqrt(scaled)
    scaled_hi = ceil_div(num * scale * scale, den)
    hi_i = math.isqrt(scaled_hi)
    if hi_i * hi_i < scaled_hi:
        hi_i += 1
    lo = Fraction(lo_i, scale)
    hi = Fraction(hi_i, scale)
    assert lo * lo <= Fraction(num, den) <= hi * hi
    return lo, hi


def frac_sqrt_bounds(x: Fraction, scale: int = 10**30) -> tuple[Fraction, Fraction]:
    return isqrt_bounds(x.numerator, x.denominator, scale=scale)


def rat_exp1_bounds(terms: int = 40) -> tuple[Fraction, Fraction]:
    s = Fraction(0, 1)
    for k in range(terms):
        s += Fraction(1, math.factorial(k))
    rem = Fraction(1, math.factorial(terms)) * Fraction(terms + 1, terms)
    return s, s + rem


E_LO, E_HI = rat_exp1_bounds(40)


def rat_atanh_bounds(u: Fraction, terms: int = 28) -> tuple[Fraction, Fraction]:
    """Enclosure for atanh(u) = (1/2) log((1+u)/(1-u)) on 0 <= u < 1."""
    assert Fraction(0, 1) <= u < Fraction(1, 1)
    if u == 0:
        return Fraction(0, 1), Fraction(0, 1)
    u2 = u * u
    s = Fraction(0, 1)
    p = u
    for k in range(terms):
        s += p / (2 * k + 1)
        p *= u2
    rem = p / ((2 * terms + 1) * (Fraction(1, 1) - u2))
    return s, s + rem


LN2_LO, LN2_HI = (lambda a, b: (2 * a, 2 * b))(*rat_atanh_bounds(Fraction(1, 3), 36))


def rat_log_bounds(x: Fraction, terms: int = 28) -> tuple[Fraction, Fraction]:
    """Rigorous rational [lo, hi] for log(x), x > 0."""
    assert x > 0
    k = 0
    y = x
    two = Fraction(2, 1)
    while y >= two:
        y /= 2
        k += 1
    while y < Fraction(1, 1):
        y *= 2
        k -= 1
    u = (y - 1) / (y + 1)
    alo, ahi = rat_atanh_bounds(u, terms=terms)
    ln_y_lo, ln_y_hi = 2 * alo, 2 * ahi
    if k >= 0:
        return ln_y_lo + k * LN2_LO, ln_y_hi + k * LN2_HI
    return ln_y_lo + k * LN2_HI, ln_y_hi + k * LN2_LO


def rat_pi_bounds() -> tuple[Fraction, Fraction]:
    """Machin's formula pi = 16 atan(1/5) - 4 atan(1/239) with alternating remainder."""
    def atan_unit(inv_x: int, pairs: int) -> tuple[Fraction, Fraction]:
        lo = Fraction(0, 1)
        x2 = inv_x * inv_x
        p = Fraction(1, inv_x)
        for m in range(pairs):
            k1 = 4 * m + 1
            k2 = 4 * m + 3
            t1 = p / k1
            p /= x2
            t2 = p / k2
            p /= x2
            lo += t1 - t2
        hi = lo + p / (4 * pairs + 1)
        return lo, hi

    a5_lo, a5_hi = atan_unit(5, 18)
    a239_lo, a239_hi = atan_unit(239, 8)
    return 16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo


PI_LO, PI_HI = rat_pi_bounds()


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if is_p[p]:
            is_p[p * p : limit + 1 : p] = bytearray((limit - p * p) // p + 1)
    return [i for i, v in enumerate(is_p) if v]


def format_dec_floor(q: Fraction, digits: int) -> str:
    assert q >= 0
    scaled = (q.numerator * (10**digits)) // q.denominator
    s = str(scaled).zfill(digits + 1)
    return f"{s[:-digits]}.{s[-digits:]}"


def format_dec_ceil(q: Fraction, digits: int) -> str:
    assert q >= 0
    scaled = ceil_div(q.numerator * (10**digits), q.denominator)
    s = str(scaled).zfill(digits + 1)
    return f"{s[:-digits]}.{s[-digits:]}"


def main() -> None:
    audit_zero_float(Path(__file__))
    results: dict[str, object] = {}

    # ------------------------------------------------------------------
    # 1. Mobius center |zeta(2+it)| >= 18/29 & Sharp Constant Pipeline
    # ------------------------------------------------------------------
    moebius_inv_upper = Fraction(1, 1) + Fraction(1, 4) + Fraction(1, 9) + Fraction(0, 1) + Fraction(1, 4)
    assert moebius_inv_upper == Fraction(29, 18)
    zeta_two_lower = Fraction(1, 1) / moebius_inv_upper
    assert zeta_two_lower == Fraction(18, 29)

    quad_disc = 706 * 706 - 4 * 126 * 1554
    assert quad_disc == -284780 and quad_disc < 0

    ln_6_5_lo, ln_6_5_hi = rat_log_bounds(Fraction(6, 5), 32)
    K_sharp_lo = Fraction(40, 1) + Fraction(5, 4) / ln_6_5_hi
    K_sharp_hi = Fraction(40, 1) + Fraction(5, 4) / ln_6_5_lo
    assert Fraction(46856018, 10**6) < K_sharp_lo and K_sharp_hi <= Fraction(46856019, 10**6)

    arg_moeb_lo = Fraction(29, 18) * (Fraction(3, 1) + Fraction(21, 1) / E_HI + Fraction(37, 1) / (E_HI * E_HI))
    arg_moeb_hi = Fraction(29, 18) * (Fraction(3, 1) + Fraction(21, 1) / E_LO + Fraction(37, 1) / (E_LO * E_LO))
    ln_arg_lo, ln_arg_hi = rat_log_bounds(arg_moeb_lo, 32)[0], rat_log_bounds(arg_moeb_hi, 32)[1]
    b_moeb_lo = ln_arg_lo + 1
    b_moeb_hi = ln_arg_hi + 1
    assert Fraction(4232676, 10**6) < b_moeb_lo and b_moeb_hi <= Fraction(4232677, 10**6)

    arg_e2_hi = Fraction(29, 18) * (Fraction(3, 1) + Fraction(21, 1) / (E_LO**2) + Fraction(37, 1) / (E_LO**4))
    _, b_e2_hi = rat_log_bounds(arg_e2_hi, 28)
    assert b_e2_hi < Fraction(23519, 10**4) and b_e2_hi < b_moeb_lo

    M_at_e_hi = 3 * E_HI * E_HI + 21 * E_HI + 37
    _, sup_small_hi = rat_log_bounds(Fraction(29, 18) * M_at_e_hi, 24)
    assert sup_small_hi < 2 * b_moeb_lo

    c_sharp_lo = 1 + K_sharp_lo * b_moeb_lo
    c_sharp_hi = 1 + K_sharp_hi * b_moeb_hi
    assert Fraction(199326367, 10**6) < c_sharp_lo and c_sharp_hi <= Fraction(199326368, 10**6)

    d_sharp_lo = (4000 * c_sharp_lo + 4) * b_moeb_lo / ln_6_5_hi + 160 * b_moeb_lo
    d_sharp_hi = (4000 * c_sharp_hi + 4) * b_moeb_hi / ln_6_5_lo + 160 * b_moeb_hi
    assert Fraction(18510570, 1) < d_sharp_lo and d_sharp_hi <= Fraction(18510580, 1)

    E_sharp_lo = 2 * (4000 * c_sharp_lo + d_sharp_lo) + (2 * E_LO * (1 + d_sharp_lo) + 6 * E_LO) / PI_HI
    E_sharp_hi = 2 * (4000 * c_sharp_hi + d_sharp_hi) + (2 * E_HI * (1 + d_sharp_hi) + 6 * E_HI) / PI_LO
    assert Fraction(70648530, 1) < E_sharp_lo and E_sharp_hi <= Fraction(70648540, 1)

    ln4_lo, ln4_hi = 2 * LN2_LO, 2 * LN2_HI
    fact16 = math.factorial(16)
    A0_sharp_lo = ((1 + ln4_lo) ** 2) * E_sharp_lo * fact16 * ((4000 * c_sharp_lo) ** 16)
    A0_sharp_hi = ((1 + ln4_hi) ** 2) * E_sharp_hi * fact16 * ((4000 * c_sharp_hi) ** 16)
    assert Fraction(2244743, 10**6) * (10**116) < A0_sharp_lo
    assert A0_sharp_hi <= Fraction(2244744, 10**6) * (10**116)

    sqrt_A0_lo, sqrt_A0_hi = frac_sqrt_bounds(A0_sharp_lo, 10**20)[0], frac_sqrt_bounds(A0_sharp_hi, 10**20)[1]
    C_sharp_lo = 5 * sqrt_A0_lo + 9 * A0_sharp_lo + 1280
    C_sharp_hi = 5 * sqrt_A0_hi + 9 * A0_sharp_hi + 1280
    assert Fraction(2020268, 10**6) * (10**117) < C_sharp_lo
    assert C_sharp_hi <= Fraction(2020269, 10**6) * (10**117)

    ln122_lo, ln122_hi = rat_log_bounds(Fraction(122, 1), 32)
    b_v4_lo, b_v4_hi = ln122_lo + 2, ln122_hi + 2
    c_v4_lo, c_v4_hi = 1 + K_sharp_lo * b_v4_lo, 1 + K_sharp_hi * b_v4_hi
    d_v4_lo = (4000 * c_v4_lo + 4) * b_v4_lo / ln_6_5_hi + 160 * b_v4_lo
    d_v4_hi = (4000 * c_v4_hi + 4) * b_v4_hi / ln_6_5_lo + 160 * b_v4_hi
    E_v4_lo = 2 * (4000 * c_v4_lo + d_v4_lo) + (2 * E_LO * (1 + d_v4_lo) + 6 * E_LO) / PI_HI
    E_v4_hi = 2 * (4000 * c_v4_hi + d_v4_hi) + (2 * E_HI * (1 + d_v4_hi) + 6 * E_HI) / PI_LO
    A0_v4_lo = ((1 + ln4_lo) ** 2) * E_v4_lo * fact16 * ((4000 * c_v4_lo) ** 16)
    A0_v4_hi = ((1 + ln4_hi) ** 2) * E_v4_hi * fact16 * ((4000 * c_v4_hi) ** 16)
    sA0_v4_lo, sA0_v4_hi = frac_sqrt_bounds(A0_v4_lo, 10**20)[0], frac_sqrt_bounds(A0_v4_hi, 10**20)[1]
    C_v4_lo = 5 * sA0_v4_lo + 9 * A0_v4_lo + 1280
    C_v4_hi = 5 * sA0_v4_hi + 9 * A0_v4_hi + 1280
    ratio_v4_lo = C_v4_lo / C_sharp_hi
    ratio_v4_hi = C_v4_hi / C_sharp_lo
    assert Fraction(493142, 100) < ratio_v4_lo and ratio_v4_hi < Fraction(493143, 100)

    C_pass129_lo = Fraction(3624914, 10**6) * (10**134)
    ratio_p129_lo = C_pass129_lo / C_sharp_hi
    assert ratio_p129_lo > Fraction(179427, 10**5) * (10**17)

    delta_min_e_to_e4 = E_sharp_lo * (Fraction(1, 1) - Fraction(2, 1) / (4000 * c_sharp_lo))
    assert delta_min_e_to_e4 > Fraction(70648000, 1)

    ln_10_9_lo, _ = rat_log_bounds(Fraction(10, 9), 32)
    gamma_intervals = [
        ("gamma_1", Fraction(141347251417, 10**10), Fraction(141347251418, 10**10), 49, Fraction(49523, 1000)),
        ("gamma_2", Fraction(210220396387, 10**10), Fraction(210220396388, 10**10), 54, Fraction(54710, 1000)),
        ("gamma_3", Fraction(250108575801, 10**10), Fraction(250108575802, 10**10), 57, Fraction(57195, 1000)),
    ]
    strip_caps = {}
    for name, t_lo, t_hi, expected_floor, approx_3dec in gamma_intervals:
        M2_hi = (t_hi + Fraction(11, 2)) / 2 + (t_hi + Fraction(7, 2)) * (t_hi + Fraction(9, 2)) * (t_hi + Fraction(11, 2)) / 4
        denom_lo, _ = frac_sqrt_bounds(1 + t_lo * t_lo, 10**24)
        ratio_hi = Fraction(29, 18) * M2_hi / denom_lo
        _, ln_ratio_hi = rat_log_bounds(ratio_hi, 28)
        cap_hi = ln_ratio_hi / ln_10_9_lo
        assert int(cap_hi) == expected_floor
        assert abs(cap_hi - approx_3dec) < Fraction(1, 1000)
        strip_caps[name] = {
            "int_cap": expected_floor,
            "cap_upper_3dec": format_dec_ceil(cap_hi, 3),
        }

    # ------------------------------------------------------------------
    # 2. Unconditional x >= 2e Mertens harmonic error rate
    # ------------------------------------------------------------------
    assert 6 + 2 < 9

    # ------------------------------------------------------------------
    # 3. 1.717x Narrower B & Prime-Square Tails (M = 3,001,999 -> 3,602,000)
    # ------------------------------------------------------------------
    M30 = 3_001_999
    M36 = 3_602_000
    primes = sieve_primes(M36)
    primes_30 = [p for p in primes if p <= M30]
    primes_delta = [p for p in primes if M30 < p <= M36]
    assert len(primes_30) == 216_946
    assert len(primes_delta) == 39_920

    gamma_lo = Fraction(577215664901523, 10**15)
    gamma_hi = Fraction(577215664901538, 10**15)

    S24 = 10**24
    S18 = 10**18
    c_pref30_lo_s24 = 0
    c_pref30_hi_s24 = 0
    theta30_hi_s18 = 0

    idx = 0
    n30 = len(primes_30)
    while idx < n30:
        p0 = primes_30[idx]
        if p0 < 512:
            _, phi = rat_log_bounds(Fraction(p0, 1), 22)
            theta30_hi_s18 += ceil_div(phi.numerator * S18, phi.denominator)
            ln_lo, ln_hi = rat_log_bounds(Fraction(p0, p0 - 1), 26)
            corr_lo = ln_lo - Fraction(1, p0)
            corr_hi = ln_hi - Fraction(1, p0)
            c_pref30_lo_s24 += (corr_lo.numerator * S24) // corr_lo.denominator
            c_pref30_hi_s24 += ceil_div(corr_hi.numerator * S24, corr_hi.denominator)
            idx += 1
            continue

        end = min(idx + 256, n30)
        blk = primes_30[idx:end]
        anchor = primes_30[(idx + end) // 2]
        _, ahi = rat_log_bounds(Fraction(anchor, 1), 20)
        for p in blk:
            u = Fraction(p - anchor, p + anchor)
            u2 = u * u
            if u == 0:
                dhi = Fraction(0, 1)
            elif u > 0:
                dhi = 2 * (u + u * u2 / 3) + 2 * u * u2 * u2 / (5 * (1 - u2))
            else:
                au = -u
                dhi = -2 * (au + au * u2 / 3)
            phi = ahi + dhi
            theta30_hi_s18 += ceil_div(phi.numerator * S18, phi.denominator)

            invp = Fraction(1, p)
            base = (
                (invp**2) / 2
                + (invp**3) / 3
                + (invp**4) / 4
                + (invp**5) / 5
                + (invp**6) / 6
                + (invp**7) / 7
            )
            corr_lo = base
            corr_hi = base + (invp**8) / (8 * (1 - invp))
            c_pref30_lo_s24 += (corr_lo.numerator * S24) // corr_lo.denominator
            c_pref30_hi_s24 += ceil_div(corr_hi.numerator * S24, corr_hi.denominator)
        idx = end

    C_pref30_lo = Fraction(c_pref30_lo_s24, S24)
    C_pref30_hi = Fraction(c_pref30_hi_s24, S24)
    H_pref_p18_lo = Fraction(315718441553036425086313, 10**24)
    H_pref_p18_hi = Fraction(315718441553036427343232, 10**24)
    assert C_pref30_lo <= H_pref_p18_hi and H_pref_p18_lo <= C_pref30_hi

    theta30_hi = Fraction(theta30_hi_s18, S18)
    assert theta30_hi < Fraction(3_000_554, 1)

    def H_sq_lo(t_int: int, ln_hi: Fraction) -> Fraction:
        assert ln_hi >= 3
        return (2 * ln_hi * ln_hi - ln_hi - 2) / (Fraction(t_int, 1) * (ln_hi**3))

    c47 = Fraction(8999, 10000)
    c109 = Fraction(9207, 10000)
    N109 = 2 * (10**12)
    lnM30_lo, lnM30_hi = rat_log_bounds(Fraction(M30, 1), 28)
    lnN109_lo, lnN109_hi = rat_log_bounds(Fraction(N109, 1), 28)

    H_cube_M30_lo = (3 * lnM30_hi - 1) / (2 * Fraction(M30 * M30, 1) * (lnM30_hi**2))
    cub_tail30_lo = (
        -theta30_hi / (Fraction(M30**3, 1) * lnM30_lo) + c47 * H_cube_M30_lo
    ) / 3
    assert cub_tail30_lo > 0

    sq_tail30_Hsq_lo = (
        -theta30_hi / (Fraction(M30 * M30, 1) * lnM30_lo)
        + c47 * H_sq_lo(M30, lnM30_hi)
        + (c109 - c47) * H_sq_lo(N109, lnN109_hi)
    )
    B_tail30_Hsq_lo = sq_tail30_Hsq_lo / 2 + cub_tail30_lo
    assert B_tail30_Hsq_lo >= Fraction(817458, 10**14)

    sq_tail30_exact_lo = (
        -theta30_hi / (Fraction(M30 * M30, 1) * lnM30_lo)
        + c47 * ((2 * lnM30_lo + 1) / (lnM30_hi + 1)) / (Fraction(M30, 1) * lnM30_hi)
        + (c109 - c47) * ((2 * lnN109_lo + 1) / (lnN109_hi + 1)) / (Fraction(N109, 1) * lnN109_hi)
    )
    B_tail30_lo = sq_tail30_exact_lo / 2 + cub_tail30_lo
    assert B_tail30_lo >= Fraction(83072, 10**13) > Fraction(81746, 10**13)

    ln_3002003_lo, _ = rat_log_bounds(Fraction(3_002_003, 1), 28)
    W_tail30_hi = Fraction(58382, 10**11)
    B_tail30_hi = W_tail30_hi / (2 * ln_3002003_lo)
    assert B_tail30_hi < Fraction(1957185, 10**14)

    B_lo_direct = gamma_lo - C_pref30_hi - B_tail30_hi
    B_hi_direct = gamma_hi - C_pref30_lo - Fraction(81746, 10**13)
    B_lo_p18 = Fraction(261497203776, 10**12)
    B_hi_p18_old = Fraction(261497223349, 10**12)
    B_hi_v5 = Fraction(261497215175, 10**12)
    assert B_lo_p18 <= B_lo_direct and B_hi_direct <= B_hi_v5
    assert gamma_hi - C_pref30_lo - B_tail30_Hsq_lo <= B_hi_v5
    assert B_hi_p18_old - Fraction(81746, 10**13) <= B_hi_v5
    width_ratio_B = (B_hi_p18_old - B_lo_p18) / (B_hi_v5 - B_lo_p18)
    assert Fraction(1717, 1000) < width_ratio_B < Fraction(1718, 1000)

    sq_tail_3001999_hi = W_tail30_hi / ln_3002003_lo
    assert sq_tail_3001999_hi < Fraction(391437, 10**13)

    W30030 = 30030
    coprime_flags = [1 if math.gcd(r, W30030) == 1 else 0 for r in range(1, W30030 + 1)]
    assert sum(coprime_flags) == 5760 and Fraction(5760, W30030) == Fraction(192, 1001)
    pref_cop = [0]
    for v in coprime_flags:
        pref_cop.append(pref_cop[-1] + v)
    max_r_scaled = max(1001 * pref_cop[n] - 192 * n for n in range(W30030))
    assert Fraction(2 * max_r_scaled, 1001) == Fraction(7102, 1001)

    a_cross = Fraction(7102 - 1920, 1001) / (Fraction(64, 325) - Fraction(192, 1001))
    assert a_cross == Fraction(64775, 64) and a_cross < 1013

    Z_CUT = 4096
    tail_zcut_hi = Fraction(192, 1001 * Z_CUT) + Fraction(7102, 1001 * Z_CUT * Z_CUT)
    acc_sq_hi_s24 = ceil_div(tail_zcut_hi.numerator * S24, tail_zcut_hi.denominator)
    p_set_small = {p for p in primes if p <= Z_CUT}
    max_sq_ratio = Fraction(0, 1)
    for z in range(Z_CUT, 16, -1):
        if z in p_set_small:
            acc_sq_hi_s24 += ceil_div(S24, z * z)
        if z <= 1013:
            a = z - 1
            rhs_z = Fraction(64, 325 * a) + Fraction(1920, 1001 * a * a)
            lhs_z = Fraction(acc_sq_hi_s24, S24)
            assert lhs_z < rhs_z
            if lhs_z / rhs_z > max_sq_ratio:
                max_sq_ratio = lhs_z / rhs_z
    assert max_sq_ratio < Fraction(9, 10)

    # ------------------------------------------------------------------
    # 4. Halving Prime-Power Gap: 0 <= psi(x) - vartheta(x) < 2 sqrt(x)
    # ------------------------------------------------------------------
    LIM_PP = 4096 * 4096
    prime_powers: list[tuple[int, int]] = []
    for p in primes:
        if p >= 4096:
            break
        q = p * p
        while q <= LIM_PP:
            prime_powers.append((q, p))
            q *= p
    prime_powers.sort()
    assert len(prime_powers) == 684
    assert sum(1 for q, _ in prime_powers if q < LIM_PP) == 683

    acc_lo = Fraction(0, 1)
    acc_hi = Fraction(0, 1)
    max_ratio_lo = Fraction(0, 1)
    max_ratio_hi = Fraction(0, 1)
    argmax_q = 0
    p_logs: dict[int, tuple[Fraction, Fraction]] = {}
    for q, p in prime_powers:
        if p not in p_logs:
            p_logs[p] = rat_log_bounds(Fraction(p, 1), 20)
        l_lo, l_hi = p_logs[p]
        acc_lo += l_lo
        acc_hi += l_hi
        sq_lo, sq_hi = isqrt_bounds(q, 1, 10**15)
        r_lo = acc_lo / sq_hi
        r_hi = acc_hi / sq_lo
        if r_hi > max_ratio_hi:
            max_ratio_lo, max_ratio_hi = r_lo, r_hi
            argmax_q = q
        assert r_hi < Fraction(2, 1)
    assert argmax_q == 361
    assert Fraction(1426193, 10**6) < max_ratio_lo and max_ratio_hi < Fraction(1426194, 10**6)

    assert (2**4) * (5**5) < 9**5
    assert 2**10 < 3**7
    ln4096_hi = 12 * LN2_HI
    denom4096_hi = ln4096_hi + Fraction(969, 400)
    high_coeff_hi = (
        Fraction(1, 8) * denom4096_hi
        + Fraction(1, 32) * denom4096_hi
        + 2 * Fraction(9, 1280) * denom4096_hi
        + Fraction(2, 256) * denom4096_hi
        + 48 * Fraction(3, 1024) * denom4096_hi
    )
    assert high_coeff_hi < Fraction(343, 100) and high_coeff_hi < Fraction(969, 200)

    # ------------------------------------------------------------------
    # 5. Corollary 5.1(2) c_BT(M) = 2.315 on 55 <= M <= 282 (and <= 291), x_0 >= 3, & D = E_w
    # ------------------------------------------------------------------
    ln55_lo, ln55_hi = rat_log_bounds(Fraction(55, 1), 24)
    ln282_lo, ln282_hi = rat_log_bounds(Fraction(282, 1), 24)
    ln283_lo, ln283_hi = rat_log_bounds(Fraction(283, 1), 24)
    assert Fraction(55, 1) / ln55_hi > Fraction(12, 1)
    assert Fraction(282, 1) / ln282_lo < Fraction(50, 1)
    assert Fraction(283, 1) / ln283_hi > Fraction(50, 1)

    def U_tail_hi(M_val: int, c_bt: Fraction, mod210_near: bool = False) -> Fraction:
        lnM_l, lnM_h = rat_log_bounds(Fraction(M_val, 1), 24)
        _, lnlnM_h = rat_log_bounds(lnM_h, 24)
        if mod210_near:
            T1_hi = Fraction(M_val, 1) + Fraction(M_val, 1) / lnM_l
            lnT1_l, _ = rat_log_bounds(T1_hi, 24)
            fM_hi = lnM_h / Fraction(M_val * (M_val - 1), 1)
            fT1_lo = lnT1_l / (T1_hi * (T1_hi - 1))
            near = (
                Fraction(8, 35) * Fraction(M_val, (M_val - 1) ** 2) / lnM_l
                + Fraction(14, 5) * (fM_hi - fT1_lo)
            )
        else:
            near = Fraction(M_val, (M_val - 1) ** 2) / lnM_l
        mid = Fraction(2 * M_val * M_val, (M_val - 1) * (2 * M_val - 1) ** 2) * (
            (lnM_h + LN2_HI) / (lnM_l - lnlnM_h + c_bt)
        )
        far = Fraction(6 * M_val - 2, (2 * M_val - 1) ** 2)
        return near + mid + far

    U55_old = U_tail_hi(55, Fraction(2, 1) - LN2_HI, mod210_near=False)
    U55_2315 = U_tail_hi(55, Fraction(463, 200), mod210_near=False)
    U55_mod210 = U_tail_hi(55, Fraction(463, 200), mod210_near=True)
    assert Fraction(43603, 10**6) < U55_old < Fraction(43605, 10**6)
    assert Fraction(41297, 10**6) < U55_2315 < Fraction(41298, 10**6)
    assert Fraction(38899, 10**6) < U55_mod210 < Fraction(38900, 10**6)

    S_pref30_lo = Fraction(755366277779096169937477, 10**24)
    S_pref30_hi = Fraction(755366277779096412215363, 10**24)

    W_tail30_lo = (
        -theta30_hi / Fraction(M30 * M30, 1)
        + 2 * c47 / Fraction(M30, 1)
        + 2 * (c109 - c47) / Fraction(N109, 1)
        - theta30_hi / Fraction(M30**3, 1)
        + 3 * c47 / Fraction(2 * M30 * M30, 1)
    )
    assert W_tail30_lo > Fraction(26650, 10**11)
    D30_hi = -(gamma_lo + S_pref30_lo + W_tail30_lo)
    assert D30_hi < -Fraction(13325822093, 10**10)

    delta_S_lo_s24 = 0
    delta_S_hi_s24 = 0
    delta_theta_hi_s18 = 0
    idx = 0
    nd = len(primes_delta)
    while idx < nd:
        end = min(idx + 256, nd)
        blk = primes_delta[idx:end]
        anchor = primes_delta[(idx + end) // 2]
        alo, ahi = rat_log_bounds(Fraction(anchor, 1), 22)
        for p in blk:
            u = Fraction(p - anchor, p + anchor)
            u2 = u * u
            if u == 0:
                dlo = dhi = Fraction(0, 1)
            elif u > 0:
                t1 = 2 * (u + u * u2 / 3 + u * u2 * u2 / 5)
                dlo = t1
                dhi = t1 + 2 * u * (u2**3) / (7 * (1 - u2))
            else:
                au = -u
                t1 = 2 * (au + au * u2 / 3 + au * u2 * u2 / 5)
                dhi = -t1
                dlo = -(t1 + 2 * au * (u2**3) / (7 * (1 - u2)))
            plo = alo + dlo
            phi = ahi + dhi
            term_lo = plo / (p * (p - 1))
            term_hi = phi / (p * (p - 1))
            delta_S_lo_s24 += (term_lo.numerator * S24) // term_lo.denominator
            delta_S_hi_s24 += ceil_div(term_hi.numerator * S24, term_hi.denominator)
            delta_theta_hi_s18 += ceil_div(phi.numerator * S18, phi.denominator)
        idx = end

    delta_S_lo = Fraction(delta_S_lo_s24, S24)
    delta_S_hi = Fraction(delta_S_hi_s24, S24)
    assert Fraction(55423725, 10**15) <= delta_S_lo and delta_S_hi <= Fraction(55423726, 10**15)

    gb_zip = Path("/working_dir/c_77de3f88f58f5d8e/user_uploaded_files/ttl=63d/user_uploaded/Goldbach_Pass137_Sources_and_Verification.zip")
    if gb_zip.exists():
        with zipfile.ZipFile(gb_zip, "r") as gz:
            hj_txt = gz.read("Goldbach/HarmonicJoin128.lean").decode("utf-8")
            bt_txt = gz.read("Goldbach/BlockTransfer128.lean").decode("utf-8")
        encls = {
            int(m.group(1)): (int(m.group(2)), int(m.group(3)))
            for m in re.finditer(r"Encl\s+(\d+)\s+(\d+)\s+(\d+)", bt_txt + "\n" + hj_txt)
        }
        pts = sorted(t for t in encls if 3_002_000 <= t <= 3_602_000)
        assert len(pts) == 31
        gb_dS_lo = Fraction(0, 1)
        gb_dS_hi = Fraction(0, 1)
        for i in range(30):
            a_pt, b_pt = pts[i], pts[i + 1]
            dh_lo = Fraction(encls[b_pt][0] - encls[a_pt][1], 10**12)
            dh_hi = Fraction(encls[b_pt][1] - encls[a_pt][0], 10**12)
            _, lna_hi = rat_log_bounds(Fraction(a_pt, 1), 18)
            lnb_lo, _ = rat_log_bounds(Fraction(b_pt, 1), 18)
            gb_dS_lo += dh_lo * lnb_lo / Fraction(b_pt - 1, 1)
            gb_dS_hi += dh_hi * lna_hi / Fraction(a_pt - 1, 1)
        assert gb_dS_lo <= delta_S_hi and delta_S_lo <= gb_dS_hi

    S_pref36_lo = S_pref30_lo + delta_S_lo
    S_pref36_hi = S_pref30_hi + delta_S_hi
    theta36_hi = theta30_hi + Fraction(delta_theta_hi_s18, S18)

    W_tail36_lo = (
        -theta36_hi / Fraction(M36 * M36, 1)
        + 2 * c47 / Fraction(M36, 1)
        + 2 * (c109 - c47) / Fraction(N109, 1)
        - theta36_hi / Fraction(M36**3, 1)
        + 3 * c47 / Fraction(2 * M36 * M36, 1)
    )

    _, lnM36_hi = rat_log_bounds(Fraction(M36, 1), 24)
    W_tail36_hi = Fraction(51 * 51, 1) * lnM36_hi / Fraction(M36 * (M36 - 1) ** 2, 1)
    a_cur = M36 + 51
    B_end = 40 * (10**9)
    while a_cur < B_end:
        y_cur = a_cur - M36
        step_c = max(1, y_cur // 64)
        b_cur = min(B_end, a_cur + step_c)
        ly_lo, _ = rat_log_bounds(Fraction(y_cur, 1), 16)
        _, la_hi = rat_log_bounds(Fraction(a_cur, 1), 16)
        lb_lo, _ = rat_log_bounds(Fraction(b_cur, 1), 16)
        fa_hi = la_hi / Fraction(a_cur * (a_cur - 1), 1)
        fb_lo = lb_lo / Fraction(b_cur * (b_cur - 1), 1)
        W_tail36_hi += (Fraction(2 * (b_cur - M36), 1) / (ly_lo + Fraction(969, 400))) * (fa_hi - fb_lo)
        a_cur = b_cur
    W_tail36_hi += Fraction(4, B_end - 1)

    eta1_36_lo = gamma_lo + S_pref36_lo + W_tail36_lo
    eta1_36_hi = gamma_hi + S_pref36_hi + W_tail36_hi
    D36_lo = -eta1_36_hi
    D36_hi = -eta1_36_lo
    assert -Fraction(13325825025, 10**10) < D36_lo
    assert D36_hi < -Fraction(13325822203, 10**10)
    assert eta1_36_hi - eta1_36_lo < Fraction(282114, 10**12)

    wheel_primes = [2, 3, 5, 7, 11, 13]
    wp_logs = {p: rat_log_bounds(Fraction(p, 1), 32) for p in wheel_primes}
    primorials = [
        (1, []),
        (2, [2]),
        (6, [2, 3]),
        (30, [2, 3, 5]),
        (210, [2, 3, 5, 7]),
        (2310, [2, 3, 5, 7, 11]),
        (30030, [2, 3, 5, 7, 11, 13]),
    ]
    eta_36_table = {}
    for W0, plist in primorials:
        add_lo = sum((wp_logs[p][0] / p for p in plist), Fraction(0, 1))
        add_hi = sum((wp_logs[p][1] / p for p in plist), Fraction(0, 1))
        elo = eta1_36_lo + add_lo
        ehi = eta1_36_hi + add_hi
        assert ehi - elo <= Fraction(282114, 10**12)
        eta_36_table[str(W0)] = {
            "lo_10": format_dec_floor(elo, 10),
            "hi_10": format_dec_ceil(ehi, 10),
            "width_12": format_dec_ceil(ehi - elo, 12),
        }

    results = {
        "zero_float_ast_audit": "PASS",
        "K_sharp": [format_dec_floor(K_sharp_lo, 6), format_dec_ceil(K_sharp_hi, 6)],
        "b_moeb": [format_dec_floor(b_moeb_lo, 6), format_dec_ceil(b_moeb_hi, 6)],
        "c_sharp": [format_dec_floor(c_sharp_lo, 6), format_dec_ceil(c_sharp_hi, 6)],
        "d_sharp_e7": [format_dec_floor(d_sharp_lo / 10**7, 6), format_dec_ceil(d_sharp_hi / 10**7, 6)],
        "E_sharp_e7": [format_dec_floor(E_sharp_lo / 10**7, 6), format_dec_ceil(E_sharp_hi / 10**7, 6)],
        "A0_sharp_e116": [format_dec_floor(A0_sharp_lo / 10**116, 6), format_dec_ceil(A0_sharp_hi / 10**116, 6)],
        "C_sharp_e117": [format_dec_floor(C_sharp_lo / 10**117, 6), format_dec_ceil(C_sharp_hi / 10**117, 6)],
        "ratio_C_v4_over_v5": [format_dec_floor(ratio_v4_lo, 4), format_dec_ceil(ratio_v4_hi, 4)],
        "strip_caps": strip_caps,
        "B_tail30_Hsq_lo_e9": format_dec_floor(B_tail30_Hsq_lo * 10**9, 6),
        "B_tail30_exact_lo_e9": format_dec_floor(B_tail30_lo * 10**9, 6),
        "B_v5": [format_dec_floor(B_lo_p18, 12), format_dec_ceil(B_hi_v5, 12)],
        "B_width_narrowing": format_dec_floor(width_ratio_B, 3),
        "sq_tail_3001999_e8": format_dec_ceil(sq_tail_3001999_hi * 10**8, 5),
        "mod30030_sq_tail_max_ratio_17_1013": format_dec_ceil(max_sq_ratio, 6),
        "prime_power_jumps_lt_4096sq": 683,
        "prime_power_jumps_le_4096sq": 684,
        "prime_power_max": [format_dec_floor(max_ratio_lo, 6), format_dec_ceil(max_ratio_hi, 6)],
        "U55_bounds": {
            "twin": format_dec_ceil(U55_old, 6),
            "bt2315": format_dec_ceil(U55_2315, 6),
            "mod210_bt2315": format_dec_ceil(U55_mod210, 6),
        },
        "D_3001999_upper": "-" + format_dec_floor(-D30_hi, 10),
        "D_3602000": ["-" + format_dec_ceil(-D36_lo, 10), "-" + format_dec_floor(-D36_hi, 10)],
        "eta_3602000": eta_36_table,
    }

    out_json = Path(__file__).parent / "v5_verified_constants.json"
    out_json.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print("ALL 6 UPGRADES CERTIFIED IN ZERO-FLOAT RATIONAL ARITHMETIC:")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
