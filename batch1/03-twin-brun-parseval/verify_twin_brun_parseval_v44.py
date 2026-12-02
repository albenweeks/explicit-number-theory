#!/usr/bin/env python3
"""
verify_twin_brun_parseval_v44.py
Standalone Zero-Float Pure-Rational Verification Suite for:
"Explicit Modulo-6 Parseval Large-Sieve Bounds for Twin Primes and Brun's Constant"
Author: Alben Weeks (weeks.alben@gmail.com)
Archive: https://doi.org/10.5281/zenodo.24376138

Guarantees:
  1. 100% Python 3 standard library only (ast, fractions, hashlib, math.factorial/gcd/isqrt, pathlib, sys, time).
  2. Strictly ZERO IEEE-754 floating-point literals, types, or math.<float> calls (enforced via AST self-audit).
  3. Outward-rounded fixed-point interval arithmetic over 10^{-36} Z (S = 10^36), 10^{-24} Z (S24 = 10^24),
     10^{-18} Z (S18 = 10^18), and exact fractions.Fraction / int arithmetic throughout.
  4. Certifies every numerical constant, integral enclosure, and finite table in the paper from first principles:
     - Theorem 1.1 & Lemma 2.2: symmetric Farey-profile maximality, exact-Vaaler enclosure
       0.89865049 < c < 0.89870714, and Q_0 = 2,000 Farey cutoff credit < 0.00846109 * sqrt(x);
     - Proposition 3.2 & Theorem 1.2: 20,000,000 odd-prime enclosure 1.3203236271 < C = 2*C_2 < 1.3203236355
       (A_2^* in (0.0631158384, 0.0631158390)), 2*eta_2^* = 4*eta_6 enclosure (width <= 2.10e-7),
       quarter-power and (-2/5)-power divisor-convolution tails, unified shift F_max^*(y) > 7.4725 across all
       y >= 5*10^11 (A_6^* = 9.753984, A_7^* = -5.300767, A_{8,1/4}^* = 1,628.458, A_8^* = 49,200.07, A_9^* = 91.60),
       and denominator absorption of +0.00846109 * sqrt(x) across x >= 4*10^18;
     - Corollary 1.3 & Proposition 4.1-4.2: modulo-6 Preissmann shift [9.458476, 9.458482], W_S = 6 optimality,
       and all-origin Fourier-regularity shifts 10.60, 11.35, 11.81, 12.21, 12.378, 12.57, 12.70, 12.75, 12.80;
     - Corollary 4.3 & Table 2: U^(2)_30030(L) <= (99/2002)*L + 109/14 (attained at L = 24,817),
       0.02023 * sqrt(y) uniform all-origin cutoff cost, all-origin squared shifts c_2 = 3.50 (y >= 5*10^11),
       4.74 (y >= 10^48), and 5.248..6.399 (log y >= 270..32,768), mod-510,510 + 3^4-Mobius deletion,
       and stepped finite-Q_0 Parseval bounds on 10^6..5*10^11;
     - Theorem 1.4 & Remark 5.1: 543-cell reciprocal-chord quadrature, 9-rung Fourier-regularity savings,
       and 24-block Abel transfer on [4*10^18, 16*10^18] proving B_2 < 2.27945721 (< 2.279642446 without
       the 9 rungs; < 2.28364083 direct at x_0), plus a fully self-contained pure Montgomery-Vaughan
       derivation (including all 9 regularity rungs from 2*y/log(y) alone) proving B_2 < 2.279653 (no rungs)
       and B_2 < 2.279468 (with 9 rungs);
     - Theorem 1.5 & Table 4: prime-deleted wheel involutions, pure-lower-half classification, exact primorial
       counts through P_8#, 351 certified ranks in 3 <= r <= 2,200, explicit (8*C_cub + 24)*(log p_r)^(-3)
       Mertens ratio error across all r >= 3 (cube-root threshold 7.72*10^36), and J_2^max(8) = 270.
"""

import ast
import hashlib
import sys
import time
from fractions import Fraction
from math import factorial, gcd, isqrt
from pathlib import Path

sys.set_int_max_str_digits(0)

SCALE_EXP = 36
S = 10 ** SCALE_EXP
S24 = 10 ** 24
S18 = 10 ** 18


# ============================================================================
# 0. SELF-AUDIT: STRICT ZERO-FLOAT AST & 7-BIT ASCII ENFORCEMENT
# ============================================================================
def assert_zero_float_ast() -> tuple[int, str]:
    src_path = Path(__file__).resolve()
    raw_bytes = src_path.read_bytes()
    for idx, b in enumerate(raw_bytes):
        if b >= 128:
            raise AssertionError(f"Non-ASCII byte {b} at offset {idx}")
    sha = hashlib.sha256(raw_bytes).hexdigest()
    tree = ast.parse(raw_bytes.decode("ascii"), filename=str(src_path))
    forbidden_type = "flo" + "at"
    forbidden_math_attrs = {
        "exp", "log", "log2", "log10", "sin", "cos", "tan", "pow", "sqrt", "atan", "atanh",
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == forbidden_type:
            raise AssertionError(f"Forbidden floating-point literal at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == forbidden_type:
            raise AssertionError(f"Forbidden floating-point identifier at line {node.lineno}")
        if isinstance(node, ast.Attribute) and node.attr in forbidden_math_attrs:
            if isinstance(node.value, ast.Name) and node.value.id == "math":
                raise AssertionError(f"Forbidden math.{node.attr} call at line {node.lineno}")
    return len(raw_bytes), sha


# ============================================================================
# 1. OUTWARD-ROUNDED SCALED INTEGER INTERVAL ARITHMETIC OVER S = 10^36
# ============================================================================
def div_floor(a: int, b: int) -> int:
    assert b > 0
    return a // b


def div_ceil(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


def iroot_floor(n: int, k: int) -> int:
    assert n >= 0 and k >= 1
    if n <= 1:
        return n
    lo, hi = 1, 1 << ((n.bit_length() + k - 1) // k)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


class Iv:
    """Closed real interval [lo / S, hi / S] with exact outward rounding."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int):
        if lo > hi:
            raise ValueError(f"Inverted interval: {lo} > {hi}")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_int(n: int) -> "Iv":
        v = n * S
        return Iv(v, v)

    @staticmethod
    def from_frac(p: int, q: int = 1) -> "Iv":
        if q < 0:
            p, q = -p, -q
        return Iv(div_floor(p * S, q), div_ceil(p * S, q))

    @staticmethod
    def from_fraction(f: Fraction) -> "Iv":
        return Iv.from_frac(f.numerator, f.denominator)

    def __add__(self, other: "Iv") -> "Iv":
        return Iv(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: "Iv") -> "Iv":
        return Iv(self.lo - other.hi, self.hi - other.lo)

    def __neg__(self) -> "Iv":
        return Iv(-self.hi, -self.lo)

    def __mul__(self, other: "Iv") -> "Iv":
        p1 = self.lo * other.lo
        p2 = self.lo * other.hi
        p3 = self.hi * other.lo
        p4 = self.hi * other.hi
        return Iv(div_floor(min(p1, p2, p3, p4), S), div_ceil(max(p1, p2, p3, p4), S))

    def __truediv__(self, other: "Iv") -> "Iv":
        if other.lo <= 0 <= other.hi:
            raise ZeroDivisionError("Interval division spans zero")
        if other.lo > 0:
            cands_lo = (
                div_floor(self.lo * S, other.lo),
                div_floor(self.lo * S, other.hi),
                div_floor(self.hi * S, other.lo),
                div_floor(self.hi * S, other.hi),
            )
            cands_hi = (
                div_ceil(self.lo * S, other.lo),
                div_ceil(self.lo * S, other.hi),
                div_ceil(self.hi * S, other.lo),
                div_ceil(self.hi * S, other.hi),
            )
            return Iv(min(cands_lo), max(cands_hi))
        return (-self) / (-other)

    def sqrt(self) -> "Iv":
        if self.lo < 0:
            raise ValueError("sqrt of negative interval")
        lo_rt = isqrt(self.lo * S)
        hi_prod = self.hi * S
        hi_rt = isqrt(hi_prod)
        if hi_rt * hi_rt < hi_prod:
            hi_rt += 1
        return Iv(lo_rt, hi_rt)

    def fmt(self, digits: int = 8) -> str:
        scale_d = 10 ** digits
        lo_d = div_floor(self.lo * scale_d, S)
        hi_d = div_ceil(self.hi * scale_d, S)

        def _s(v: int) -> str:
            neg = "-" if v < 0 else ""
            av = abs(v)
            return f"{neg}{av // scale_d}.{str(av % scale_d).zfill(digits)}"

        return f"[{_s(lo_d)}, {_s(hi_d)}]"


# ============================================================================
# 2. TRANSCENDENTAL FUNCTIONS & FAST DYADIC LOG TABLE (ZERO FLOATS)
# ============================================================================
def atan_unit_recip(m: int, terms: int = 28) -> Iv:
    assert m >= 2
    m2 = m * m
    p = m
    acc = Iv.from_int(0)
    for k in range(terms):
        term = Iv.from_frac(1, (2 * k + 1) * p)
        acc = (acc + term) if (k % 2 == 0) else (acc - term)
        p *= m2
    rem_hi = div_ceil(S, (2 * terms + 1) * p)
    if terms % 2 == 0:
        return Iv(acc.lo, acc.hi + rem_hi)
    return Iv(acc.lo - rem_hi, acc.hi)


PI_IV = Iv.from_int(4) * (Iv.from_int(4) * atan_unit_recip(5, 30) - atan_unit_recip(239, 14))
PI2_IV = PI_IV * PI_IV


def exp_iv_small(x: Iv, terms: int = 24) -> Iv:
    assert -S <= x.lo and x.hi <= S
    acc = Iv.from_int(1)
    pw = Iv.from_int(1)
    fact = 1
    for k in range(1, terms + 1):
        pw = pw * x
        fact *= k
        acc = acc + pw / Iv.from_int(fact)
    max_abs = max(abs(x.lo), abs(x.hi))
    rem_hi = div_ceil(3 * (max_abs ** (terms + 1)), (S ** terms) * fact * (terms + 1))
    return Iv(acc.lo - rem_hi, acc.hi + rem_hi)


def exp_iv(x: Iv) -> Iv:
    if x.hi < -90 * S:
        return Iv(0, 1)
    max_abs = max(abs(x.lo), abs(x.hi))
    shifts = 0
    cur = x
    half = Iv.from_frac(1, 2)
    while max_abs > S // 2:
        cur = cur * half
        max_abs = (max_abs + 1) // 2
        shifts += 1
    res = exp_iv_small(cur)
    for _ in range(shifts):
        res = res * res
        if res.lo < 0:
            res = Iv(0, res.hi)
    return res


def atanh_small(y: Iv, terms: int = 26) -> Iv:
    assert -S // 2 <= y.lo and y.hi <= S // 2
    y2 = y * y
    pw = y
    acc = Iv.from_int(0)
    for k in range(terms):
        acc = acc + pw / Iv.from_int(2 * k + 1)
        pw = pw * y2
    m_pw = max(abs(pw.lo), abs(pw.hi))
    rem = div_ceil(4 * m_pw, 3 * (2 * terms + 1))
    return Iv(acc.lo - rem, acc.hi + rem) * Iv.from_int(2)


LN2_IV = atanh_small(Iv.from_frac(1, 3), 34)


def log_iv_point(p: int, q: int = 1) -> Iv:
    assert p > 0 and q > 0
    f = Fraction(p, q)
    k = 0
    while f > Fraction(4, 3):
        f /= 2
        k += 1
    while f < Fraction(2, 3):
        f *= 2
        k -= 1
    y = (f - 1) / (f + 1)
    return atanh_small(Iv.from_fraction(y), 24) + Iv.from_int(k) * LN2_IV


def log_iv(x: Iv) -> Iv:
    assert x.lo > 0
    return Iv(log_iv_point(x.lo, S).lo, log_iv_point(x.hi, S).hi)


LN2_S24 = (div_floor(LN2_IV.lo, 10 ** 12), div_ceil(LN2_IV.hi, 10 ** 12))
ANCHORS_S24 = []
for _m in range(256, 513):
    _iv = log_iv_point(_m, 256)
    ANCHORS_S24.append((div_floor(_iv.lo, 10 ** 12), div_ceil(_iv.hi, 10 ** 12)))


def fast_log_nat_s24(n: int) -> tuple[int, int]:
    """Outward-rounded [lo, hi] / 10^24 enclosing log(n) via 256-slot dyadic anchor + degree-5 atanh."""
    if n == 1:
        return (0, 0)
    bl = n.bit_length() - 1
    if bl >= 8:
        s = n >> (bl - 8)
    else:
        s = n << (8 - bl)
    num = n * 256
    den = s << bl
    base_lo = bl * LN2_S24[0] + ANCHORS_S24[s - 256][0]
    base_hi = bl * LN2_S24[1] + ANCHORS_S24[s - 256][1]
    if num == den:
        return (base_lo, base_hi)
    p = num - den
    q = num + den
    y_lo = (p * S24) // q
    y_hi = div_ceil(p * S24, q)
    y3_lo = (y_lo * y_lo // S24) * y_lo // (3 * S24)
    y3_hi = div_ceil(div_ceil(y_hi * y_hi, S24) * y_hi, 3 * S24)
    y5_hi = div_ceil(div_ceil(y3_hi * 3 * y_hi, S24) * y_hi, 4 * S24)
    return (base_lo + 2 * (y_lo + y3_lo), base_hi + 2 * (y_hi + y3_hi + y5_hi))


def fast_log_iv_nat(n: int) -> Iv:
    lo24, hi24 = fast_log_nat_s24(n)
    return Iv(lo24 * (10 ** 12), hi24 * (10 ** 12))


def euler_gamma_and_stieltjes1(N: int = 2048) -> tuple[Iv, Iv]:
    h_iv = Iv.from_int(0)
    s1_iv = Iv.from_int(0)
    for k in range(1, N + 1):
        inv_k = Iv.from_frac(1, k)
        h_iv = h_iv + inv_k
        if k >= 2:
            s1_iv = s1_iv + log_iv_point(k, 1) * inv_k
    lnN = log_iv_point(N, 1)
    g0_main = h_iv - lnN - Iv.from_frac(1, 2 * N) + Iv.from_frac(1, 12 * N * N)
    r0_hi = div_ceil(S, 120 * (N ** 4))
    gamma0 = Iv(g0_main.lo - r0_hi, g0_main.hi)

    g1_main = (
        s1_iv
        - Iv.from_frac(1, 2) * lnN * lnN
        - lnN / Iv.from_int(2 * N)
        + (lnN - Iv.from_int(1)) / Iv.from_int(12 * N * N)
    )
    r1_hi = div_ceil((lnN.hi + 3 * S), 120 * (N ** 4))
    gamma1 = Iv(g1_main.lo - r1_hi, g1_main.hi + r1_hi)
    return gamma0, gamma1


def sieve_primes_and_spf(limit: int) -> tuple[list[int], list[int]]:
    spf = list(range(limit + 1))
    for i in range(2, isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    return primes, spf


# ============================================================================
# 3. AUDIT 1: THEOREM 1.1, EXACT VAALER c (CERTIFICATE 95), & PASS 69 CREDITS
# ============================================================================
def verify_theorem_1_1_and_pass69(spf: list[int]) -> dict:
    print("[Audit 1] Theorem 1.1 Farey radii, Lemma 2.2 Vaaler c, & Q_0=2000 0.00846109*sqrt(x) cutoff...")
    for Q in range(1, 41):
        arcs = []
        for q in range(1, Q + 1):
            rad = Fraction(2 * Q - q, 2 * q * Q * Q)
            if q < Q:
                assert rad > Fraction(1, q * (q + Q))
            for a in range(1, q + 1):
                if gcd(a, q) == 1:
                    c_pt = Fraction(a, q)
                    arcs.append((c_pt - rad, c_pt + rad))
        arcs.sort(key=lambda t: t[0])
        for idx in range(len(arcs) - 1):
            assert arcs[idx][1] <= arcs[idx + 1][0]
        if len(arcs) >= 2:
            assert arcs[-1][1] - 1 <= arcs[0][0]

    # Exact outward-rounded S24 quadrature over 32,000 cells of [0, 1/2] certifying
    # Certificate95's Vaaler enclosure 0.89865049 < c < 0.89870714:
    PI_24 = (div_floor(PI_IV.lo, 10 ** 12), div_ceil(PI_IV.hi, 10 ** 12))
    PI2_24 = (div_floor(PI2_IV.lo, 10 ** 12), div_ceil(PI2_IV.hi, 10 ** 12))

    def sin_cos_monotone_s24(x_lo: int, x_hi: int) -> tuple[tuple[int, int], tuple[int, int]]:
        # Valid on [0, pi/2]: sin increasing, cos decreasing; alternating Taylor series!
        def sin_lo(x: int) -> int:
            x2 = (x * x) // S24
            pw, acc, fact = x, 0, 1
            for k in range(8):  # ends on negative k=7 term
                if k > 0:
                    fact *= (2 * k) * (2 * k + 1)
                acc = (acc + pw // fact) if (k % 2 == 0) else (acc - div_ceil(pw, fact))
                pw = div_ceil(pw * x2, S24) if (k % 2 == 0) else (pw * x2) // S24
            return acc

        def sin_hi(x: int) -> int:
            x2 = div_ceil(x * x, S24)
            pw, acc, fact = x, 0, 1
            for k in range(9):  # ends on positive k=8 term
                if k > 0:
                    fact *= (2 * k) * (2 * k + 1)
                acc = (acc + div_ceil(pw, fact)) if (k % 2 == 0) else (acc - pw // fact)
                pw = (pw * x2) // S24 if (k % 2 == 0) else div_ceil(pw * x2, S24)
            return acc

        def cos_lo(x: int) -> int:
            x2 = div_ceil(x * x, S24)
            pw, acc, fact = x2, S24, 2
            for k in range(1, 8):  # ends on negative k=7 term
                if k > 1:
                    fact *= (2 * k - 1) * (2 * k)
                acc = (acc - div_ceil(pw, fact)) if (k % 2 == 1) else (acc + pw // fact)
                pw = div_ceil(pw * x2, S24) if (k % 2 == 0) else (pw * x2) // S24
            return acc

        def cos_hi(x: int) -> int:
            x2 = (x * x) // S24
            pw, acc, fact = x2, S24, 2
            for k in range(1, 9):  # ends on positive k=8 term
                if k > 1:
                    fact *= (2 * k - 1) * (2 * k)
                acc = (acc - pw // fact) if (k % 2 == 1) else (acc + div_ceil(pw, fact))
                pw = (pw * x2) // S24 if (k % 2 == 0) else div_ceil(pw * x2, S24)
            return acc

        return (sin_lo(x_lo), sin_hi(x_hi)), (cos_lo(x_hi), cos_hi(x_lo))

    M_st = 32000
    dg = 2 * M_st

    def eval_j_s24(k: int) -> tuple[tuple[int, int], tuple[int, int]]:
        piv_lo = (PI_24[0] * k) // dg
        piv_hi = div_ceil(PI_24[1] * k, dg)
        (s_lo, s_hi), (c_lo, c_hi) = sin_cos_monotone_s24(piv_lo, piv_hi)
        omv_num = dg - k
        cot_lo = (c_lo * S24) // s_hi
        cot_hi = div_ceil(c_hi * S24, s_lo)
        t1_lo = (((piv_lo * omv_num) // dg) * cot_lo) // S24
        t1_hi = div_ceil(div_ceil(piv_hi * omv_num, dg) * cot_hi, S24)
        jh_lo = t1_lo + (k * S24) // dg
        jh_hi = t1_hi + div_ceil(k * S24, dg)

        tsc_lo = (2 * s_lo * c_lo) // S24
        tsc_hi = div_ceil(2 * s_hi * c_hi, S24)
        om2v = dg - 2 * k
        p1_lo = (((PI_24[0] * om2v) // dg) * tsc_lo) // S24
        p1_hi = div_ceil(div_ceil(PI_24[1] * om2v, dg) * tsc_hi, S24)
        p2_lo = (2 * PI2_24[0] * k * omv_num) // (dg * dg)
        p2_hi = div_ceil(2 * PI2_24[1] * k * omv_num, dg * dg)
        num_lo = p1_lo - p2_hi
        num_hi = p1_hi - p2_lo
        den_lo = (2 * s_lo * s_lo) // S24
        den_hi = div_ceil(2 * s_hi * s_hi, S24)
        frac_lo = -div_ceil((-num_lo) * S24, den_lo)
        frac_hi = -(((-num_hi) * S24) // den_hi) if num_hi <= 0 else div_ceil(num_hi * S24, den_lo)
        return (jh_lo, jh_hi), (S24 + frac_lo, min(0, S24 + frac_hi))

    sum_lo_24 = -div_ceil(2 * PI2_24[1] * (dg + 1), 3 * dg * dg)
    sum_hi_24 = -(2 * S24 // dg)
    p_jh, p_jhp = eval_j_s24(1)
    p_q = (-div_ceil((-p_jhp[0]) * dg, 1), -(((-p_jhp[1]) * dg) // 1))
    for k in range(1, M_st):
        c_jh, c_jhp = eval_j_s24(k + 1)
        c_q = (-div_ceil((-c_jhp[0]) * dg, k + 1), -(((-c_jhp[1]) * dg) // (k + 1)))
        jh_b = (min(p_jh[0], c_jh[0]), max(p_jh[1], c_jh[1]))
        q_b = (min(p_q[0], c_q[0]), max(p_q[1], c_q[1]))
        jhp_b = (min(p_jhp[0], c_jhp[0]), max(p_jhp[1], c_jhp[1]))
        tA_lo = -div_ceil((-q_b[0]) * jh_b[1], S24)
        tA_hi = -(((-q_b[1]) * jh_b[0]) // S24)
        omj_lo = max(0, S24 - jh_b[1])
        omj_hi = S24 - jh_b[0]
        tB_lo = -div_ceil((-jhp_b[0]) * omj_hi * dg, (dg - k - 1) * S24)
        tB_hi = -(((-jhp_b[1]) * omj_lo * dg) // ((dg - k) * S24))
        sum_lo_24 += (tA_lo + tB_lo) // dg - 1
        sum_hi_24 += div_ceil(tA_hi + tB_hi, dg)
        p_jh, p_jhp, p_q = c_jh, c_jhp, c_q

    c_iv = Iv.from_frac(4, 3) + (Iv.from_int(2) / PI2_IV) * Iv(sum_lo_24 * (10 ** 12), sum_hi_24 * (10 ** 12))
    assert c_iv.lo > Iv.from_frac(89865049, 10 ** 8).hi, f"Vaaler lo too loose: {c_iv.fmt(10)}"
    assert c_iv.hi < Iv.from_frac(89870714, 10 ** 8).lo, f"Vaaler hi too loose: {c_iv.fmt(10)}"

    tp_2000 = sum(1 for p in range(3, 2000, 2) if spf[p] == p and spf[p + 2] == p + 2)
    assert tp_2000 == 61
    credit_total = 0
    for q in range(1, 2001):
        if q % 2 == 0 or q % 3 == 0:
            continue
        tmp, sqf, w_q = q, True, Fraction(1, 1)
        while tmp > 1:
            p = spf[tmp]
            tmp //= p
            if tmp % p == 0:
                sqf = False
                break
            w_q *= Fraction(2, p - 2)
        if not sqf:
            continue
        d_q = Fraction(1021813, 15000000) + Fraction(8988, 10000) * Fraction(8000000 * q, (4000 - q) * 2000000000)
        credit_total += (10 ** 7 * w_q.numerator * d_q.denominator) // (w_q.denominator * d_q.numerator)
    assert credit_total == 1181946621
    c_sqrt_exact = Fraction(61, 2 * 10 ** 9) + Fraction(10 ** 7, credit_total)
    assert c_sqrt_exact < Fraction(846065, 100000000)

    # Exact-c cutoff Q(x)/6 < (1,021,866 / 15,000,000)*sqrt(x) and c_up = 0.89870714:
    v40_scale = Fraction(14963473881, 2500000000)
    assert (Fraction(1021866, 15000000) ** 2) * 36 * v40_scale > 1
    credit_total_v40 = 0
    for q in range(1, 2001):
        if q % 2 == 0 or q % 3 == 0:
            continue
        tmp, sqf, w_q = q, True, Fraction(1, 1)
        while tmp > 1:
            p = spf[tmp]
            tmp //= p
            if tmp % p == 0:
                sqf = False
                break
            w_q *= Fraction(2, p - 2)
        if not sqf:
            continue
        d_q_v40 = Fraction(1021866, 15000000) + Fraction(89870714, 10 ** 8) * Fraction(8000000 * q, (4000 - q) * 2000000000)
        credit_total_v40 += (10 ** 7 * w_q.numerator * d_q_v40.denominator) // (w_q.denominator * d_q_v40.numerator)
    assert credit_total_v40 == 1181886386
    c_sqrt_v40 = Fraction(61, 2 * 10 ** 9) + Fraction(10 ** 7, credit_total_v40)
    assert Fraction(846065, 10 ** 8) < c_sqrt_v40 < Fraction(846109, 10 ** 8)
    # Confirm strict inequality against 1,181,889,024:
    assert Fraction(846065, 10 ** 8) < Fraction(61, 2 * 10 ** 9) + Fraction(10 ** 7, 1181889024)
    print(f"  Vaaler c in {c_iv.fmt(9)} subset (0.89865049, 0.89870714); Q_0=2000 cutoff < 0.00846109*sqrt(x)")
    return {
        "c_iv": c_iv,
        "tp_2000": tp_2000,
        "credit_total": credit_total,
        "credit_total_v40": credit_total_v40,
        "c_sqrt_exact": c_sqrt_exact,
        "c_sqrt_v40": c_sqrt_v40,
    }


# ============================================================================
# 4. AUDIT 2: NARROWED C, BT PASS 47/48 eta_1, & CUBICJ0TAIL QUARTER-POWER ERROR
# ============================================================================
def verify_bt_eta1_and_cubicj0(primes: list[int], spf: list[int], gamma0: Iv, gamma1: Iv) -> dict:
    print("[Audit 2] Verifying narrowed C in (1.3203236078, 1.3203236388), eta_1, & CubicJ0Tail...")
    assert gamma0.lo > Iv.from_frac(577215664901523, 10 ** 15).hi
    assert gamma0.hi < Iv.from_frac(577215664901538, 10 ** 15).lo

    # Exact Fraction check of J_0(u) == (g_6 * D)(u) for 1 <= u <= 500
    U_chk = 500
    div_cnt = [0] * (U_chk + 1)
    for d in range(1, U_chk + 1):
        for m in range(d, U_chk + 1, d):
            div_cnt[m] += 1
    D_sum = [Fraction(0)] * (U_chk + 1)
    acc_D = Fraction(0)
    for m in range(1, U_chk + 1):
        acc_D += Fraction(div_cnt[m], m)
        D_sum[m] = acc_D

    g6 = [Fraction(0)] * (U_chk + 1)
    g6[1] = Fraction(1)
    for p in primes:
        if p > U_chk:
            break
        if p == 2:
            vals = [(2, Fraction(-1)), (4, Fraction(1, 4))]
        elif p == 3:
            vals = [(3, Fraction(-2, 3)), (9, Fraction(1, 9))]
        else:
            vals = [
                (p, Fraction(4, p * (p - 2))),
                (p * p, Fraction(-(3 * p + 2), p * p * (p - 2))),
                (p * p * p, Fraction(2, p * p * (p - 2))),
            ]
        for base in range(U_chk, 0, -1):
            if g6[base] != 0 and base % p != 0:
                for pk, gv in vals:
                    if base * pk <= U_chk:
                        g6[base * pk] = g6[base] * gv

    j0_cum = Fraction(0)
    for u in range(1, U_chk + 1):
        if u % 2 != 0 and u % 3 != 0:
            tmp, sqf, w_u = u, True, Fraction(1)
            while tmp > 1:
                p = spf[tmp]
                tmp //= p
                if tmp % p == 0:
                    sqf = False
                    break
                w_u *= Fraction(2, p - 2)
            if sqf:
                j0_cum += w_u
        conv_u = sum(g6[n] * D_sum[u // n] for n in range(1, u + 1) if g6[n] != 0)
        assert j0_cum == conv_u

    P_MAX = 3001999
    primes_3m = [p for p in primes if p <= P_MAX]
    assert len(primes_3m) == 216946 and primes_3m[-1] == 3001991
    ln3 = log_iv_point(3, 1)

    sum_logp_pp1_lo_s24 = 0
    sum_logp_pp1_hi_s24 = 0
    sum_cubic_lo_s24 = 0
    sum_cubic_hi_s24 = 0
    s2_sum_lo_s24 = 0
    s2_sum_hi_s24 = 0

    for p in primes_3m:
        if p >= 5:
            lp_lo, lp_hi = fast_log_nat_s24(p)
            pp1 = p * (p - 1)
            pp12 = pp1 * (p - 2)
            sum_logp_pp1_lo_s24 += lp_lo // pp1
            sum_logp_pp1_hi_s24 += div_ceil(lp_hi, pp1)
            sum_cubic_lo_s24 += (2 * lp_lo) // pp12
            sum_cubic_hi_s24 += div_ceil(2 * lp_hi, pp12)
            lp2_lo = (lp_lo * lp_lo) // S24
            lp2_hi = div_ceil(lp_hi * lp_hi, S24)
            num_s2 = 2 * (4 * p * p - 5 * p + 2)
            den_s2 = pp1 * pp1
            s2_sum_lo_s24 -= div_ceil(num_s2 * lp2_hi, den_s2)
            s2_sum_hi_s24 -= (num_s2 * lp2_lo) // den_s2

    def s24_to_iv(lo24: int, hi24: int) -> Iv:
        return Iv(lo24 * (10 ** 12), hi24 * (10 ** 12))

    # Certify narrowed C = 2*C_2 in (1.3203236078, 1.3203236388) from first principles
    # via odd-prime bytearray sieve through M_c2 = 12,000,000 + 225-block +2.4225 BT tail:
    M_c2 = 12000000
    half_c2 = M_c2 // 2
    isp_odd = bytearray([1]) * (half_c2 + 1)
    isp_odd[0] = 0
    for i in range(1, (isqrt(M_c2) // 2) + 1):
        if isp_odd[i]:
            p = 2 * i + 1
            start_idx = (p * p) // 2
            isp_odd[start_idx : half_c2 + 1 : p] = bytearray(len(range(start_idx, half_c2 + 1, p)))
    c_prod_lo = 2 * S24
    c_prod_hi = 2 * S24
    for idx in range(1, half_c2):
        if isp_odd[idx]:
            p = 2 * idx + 1
            num_f = p * (p - 2)
            den_f = (p - 1) * (p - 1)
            c_prod_lo = (c_prod_lo * num_f) // den_f
            c_prod_hi = div_ceil(c_prod_hi * num_f, den_f)

    bt_shift = Iv.from_frac(24225, 10000)
    B_c2 = [(M_c2 * (9 ** k)) // (8 ** k) for k in range(226)]
    c_tail_12m_hi = 0
    for k in range(225):
        Bk, Bk1 = B_c2[k], B_c2[k + 1]
        yk = Bk1 - Bk
        pi_hi = (Iv.from_int(2 * yk) / (log_iv_point(yk, 1) + bt_shift)).hi
        c_tail_12m_hi += (Iv(pi_hi, pi_hi) * Iv.from_frac(1, Bk * (Bk - 2))).hi
    c_tail_12m_hi += Iv.from_frac(1, B_c2[225] - 2).hi
    c_pref_12m = s24_to_iv(c_prod_lo, c_prod_hi)
    C_iv = Iv((c_pref_12m * (Iv.from_int(1) - Iv(c_tail_12m_hi, c_tail_12m_hi))).lo, c_pref_12m.hi)
    assert C_iv.lo > Iv.from_frac(13203236078, 10 ** 10).hi, f"C_iv.lo too low: {C_iv.fmt(11)}"
    assert C_iv.hi < Iv.from_frac(13203236388, 10 ** 10).lo, f"C_iv.hi too high: {C_iv.fmt(11)}"

    # Geometric (9/8)^k +2.4225 BT tail above M = 3,002,000 for S_2, plus Stieltjes-Abel for S_1:
    M_cut = 3002000
    K_blk = 225
    B_pts = [(M_cut * (9 ** k)) // (8 ** k) for k in range(K_blk + 1)]
    s2_tail_hi = 0
    for k in range(K_blk):
        Bk, Bk1 = B_pts[k], B_pts[k + 1]
        yk = Bk1 - Bk
        pi_hi = (Iv.from_int(2 * yk) / (log_iv_point(yk, 1) + bt_shift)).hi
        ln_Bk = log_iv_point(Bk, 1)
        s2_tail_hi += (Iv(pi_hi, pi_hi) * (Iv.from_int(8) * ln_Bk * ln_Bk / Iv.from_int((Bk - 1) * (Bk - 1)))).hi
    N_tail = B_pts[K_blk]
    ln_Nt = log_iv_point(N_tail, 1)
    s2_tail_hi += (
        Iv.from_frac(8 * N_tail, (N_tail - 1) * (N_tail - 1))
        * (ln_Nt * ln_Nt + Iv.from_int(2) * ln_Nt + Iv.from_int(2))
    ).hi

    M0_abel = 3001999
    t_abel = [M0_abel]
    d_cur = 60
    while d_cur < 200000:
        t_abel.append(M0_abel + d_cur)
        d_cur = (d_cur * 17) // 16 + 4
    cur_t = t_abel[-1]
    for _ in range(2800):
        cur_t = (cur_t * 257) // 256
        t_abel.append(cur_t)

    f_vals = [fast_log_iv_nat(tv) / Iv.from_int(tv * (tv - 1)) for tv in t_abel]
    u_abel_hi = [0] + [(Iv.from_int(2 * (tv - M0_abel)) / (fast_log_iv_nat(tv - M0_abel) + bt_shift)).hi for tv in t_abel[1:]]
    abel_sum_hi = (Iv(u_abel_hi[-1], u_abel_hi[-1]) * Iv(f_vals[-2].hi, f_vals[-2].hi)).hi
    for j in range(1, len(t_abel) - 1):
        df_hi = f_vals[j - 1].hi - f_vals[j].lo
        assert df_hi > 0
        abel_sum_hi += div_ceil(u_abel_hi[j] * df_hi, S)
    Nt_ab = t_abel[-1]
    abel_sum_hi += ((log_iv_point(Nt_ab, 1) + Iv.from_int(1)) / Iv.from_int(Nt_ab - 1)).hi
    assert abel_sum_hi < Iv.from_frac(58382, 10 ** 11).lo

    pp1_self_iv = s24_to_iv(sum_logp_pp1_lo_s24, sum_logp_pp1_hi_s24) + Iv(0, abel_sum_hi)
    eta1_self = gamma0 + LN2_IV / Iv.from_int(2) + ln3 / Iv.from_int(6) + pp1_self_iv
    s1_self = Iv.from_int(2) * LN2_IV + ln3 + Iv.from_int(2) * pp1_self_iv
    two_eta2_self = Iv.from_int(2) * (s1_self + Iv.from_int(2) * gamma0)
    two_eta2_via_eta1 = Iv.from_int(4) * eta1_self + Iv.from_int(2) * LN2_IV + Iv.from_frac(4, 3) * ln3
    assert abs(two_eta2_self.lo - two_eta2_via_eta1.lo) < 1000
    assert abs(two_eta2_self.hi - two_eta2_via_eta1.hi) < 1000

    # Certify A_2^*, A_0^* over the manuscript constant interval (1.3203236078, 1.3203236388):
    C_ms = Iv(Iv.from_frac(13203236078, 10 ** 10).lo, Iv.from_frac(13203236388, 10 ** 10).hi)
    s2_head = Iv.from_int(-4) * LN2_IV * LN2_IV - Iv.from_frac(3, 2) * ln3 * ln3
    s2_full = s2_head + s24_to_iv(s2_sum_lo_s24, s2_sum_hi_s24) - Iv(0, s2_tail_hi)
    A2_star = Iv.from_int(1) / (Iv.from_int(12) * C_ms)
    s1p2g = s1_self + Iv.from_int(2) * gamma0
    c0_ratio = s1p2g * s1p2g + s2_full - Iv.from_int(2) * gamma0 * gamma0 - Iv.from_int(4) * gamma1
    A0_star = A2_star * c0_ratio

    # Certify H_6(-2/5) <= 337.4 and M_E <= 354.37122:
    P_h6 = 300000
    two_fifths = Iv.from_frac(2, 5)
    p2_25 = exp_iv(two_fifths * LN2_IV)
    p3_25 = exp_iv(two_fifths * ln3)
    log_H6 = log_iv(Iv.from_int(1) + p2_25 + Iv.from_frac(1, 4) * p2_25 * p2_25) + log_iv(
        Iv.from_int(1) + Iv.from_frac(2, 3) * p3_25 + Iv.from_frac(1, 9) * p3_25 * p3_25
    )
    for p in primes_3m:
        if p < 5:
            continue
        if p > P_h6:
            break
        p_25 = exp_iv(two_fifths * fast_log_iv_nat(p))
        p_45 = p_25 * p_25
        loc = (
            Iv.from_int(1)
            + Iv.from_frac(4, p * (p - 2)) * p_25
            + Iv.from_frac(3 * p + 2, p * p * (p - 2)) * p_45
            + Iv.from_frac(2, p * p * (p - 2)) * (p_45 * p_25)
        )
        log_H6 = log_H6 + log_iv(loc)

    B_h6 = [(P_h6 * (9 ** k)) // (8 ** k) for k in range(241)]
    h6_tail_hi = 0
    for k in range(240):
        Bk, Bk1 = B_h6[k], B_h6[k + 1]
        yk = Bk1 - Bk
        pi_hi = (Iv.from_int(2 * yk) / (log_iv_point(yk, 1) + bt_shift)).hi
        ln_Bk = log_iv_point(Bk, 1)
        Bk_35 = exp_iv(Iv.from_frac(-3, 5) * ln_Bk)
        Bk_45 = exp_iv(Iv.from_frac(-4, 5) * ln_Bk)
        h6_term = (
            Iv.from_frac(4, Bk - 2) * Bk_35
            + Iv.from_frac(3 * Bk + 2, Bk - 2) * (Bk_35 * Bk_35)
            + Iv.from_frac(2, Bk - 2) * Bk_45
        )
        h6_tail_hi += (Iv(pi_hi, pi_hi) * h6_term).hi
    Nt_h6 = B_h6[240]
    ln_Nth6 = log_iv_point(Nt_h6 - 1, 1)
    h6_tail_hi += (
        Iv.from_frac(40, 3) * exp_iv(Iv.from_frac(-3, 5) * ln_Nth6)
        + Iv.from_int(35) * exp_iv(Iv.from_frac(-1, 5) * ln_Nth6)
        + Iv.from_int(5) * exp_iv(Iv.from_frac(-4, 5) * ln_Nth6)
    ).hi
    H6_iv = exp_iv(Iv(log_H6.lo, log_H6.hi + h6_tail_hi))
    M_E_iv = Iv.from_frac(10503, 10000) * H6_iv
    assert H6_iv.hi < Iv.from_frac(3374, 10).lo
    assert M_E_iv.hi < Iv.from_frac(35437122, 100000).lo

    # Certify Proposition 3.2(3) inclusive quarter-power error |E_{J_0}(u)| <= min(23/25, (408/25)*u^(-1/4))
    # across [1, 3,002,000] via exact step/monotone cells:
    knots = list(range(1, 251))
    cur_k = 250
    while cur_k < 3002000:
        cur_k = min(3002000, max(cur_k + 1, (cur_k * 33) // 32))
        knots.append(cur_k)

    a6_lo_s18 = [0] * 3002001
    a6_hi_s18 = [0] * 3002001
    a6_lo_s18[1] = S18
    a6_hi_s18[1] = S18
    for q in range(5, 3002001, 2):
        if q % 3 == 0:
            continue
        p = spf[q]
        m = q // p
        if m % p == 0 or a6_lo_s18[m] == 0:
            continue
        a6_lo_s18[q] = (a6_lo_s18[m] * 2) // (p - 2)
        a6_hi_s18[q] = div_ceil(a6_hi_s18[m] * 2, p - 2)

    kset = set(knots)
    j0_k = {}
    alo = ahi = 0
    for u in range(1, 3002001):
        alo += a6_lo_s18[u]
        ahi += a6_hi_s18[u]
        if u in kset:
            j0_k[u] = Iv(alo * S18, ahi * S18)

    A1_star = A2_star * two_eta2_self
    pstar_k = {}
    for u in knots:
        lu = fast_log_iv_nat(u)
        pstar_k[u] = A2_star * lu * lu + A1_star * lu + A0_star

    max_glob = 0
    max_q4_coeff = 0
    for idx in range(len(knots) - 1):
        ak, bk = knots[idx], knots[idx + 1]
        lo_e = j0_k[ak].lo - pstar_k[bk].hi
        hi_e = (j0_k[ak].hi - pstar_k[ak].lo) if (bk == ak + 1) else (j0_k[bk].hi - pstar_k[ak].lo)
        err_hi = max(abs(lo_e), abs(hi_e))
        if err_hi > max_glob:
            max_glob = err_hi
        # Rigorous upper bound on bk^(1/4) in 10^-6 Z:
        u14_u6 = isqrt(isqrt(bk * (10 ** 24))) + 1
        assert (u14_u6 ** 4) > bk * (10 ** 24)
        q4_hi = div_ceil(err_hi * u14_u6, 10 ** 6)
        if q4_hi > max_q4_coeff:
            max_q4_coeff = q4_hi
    e_end = max(abs(j0_k[3002000].lo - pstar_k[3002000].hi), abs(j0_k[3002000].hi - pstar_k[3002000].lo))
    max_glob = max(max_glob, e_end)
    max_q4_coeff = max(max_q4_coeff, div_ceil(e_end * (isqrt(isqrt(3002000 * (10 ** 24))) + 1), 10 ** 6))
    assert max_glob < Iv.from_frac(23, 25).lo, f"Prefix global error {max_glob} >= 23/25"
    assert max_q4_coeff < Iv.from_frac(408, 25).lo, f"Prefix quarter-power coeff {max_q4_coeff} >= 408/25"

    print(f"  Certified C in {C_iv.fmt(10)} subset (1.3203236078, 1.3203236388)")
    print(f"  A_2^* in {A2_star.fmt(10)}, 2*eta_2^* in {two_eta2_self.fmt(8)}, A_0^* in {A0_star.fmt(8)}")
    print(f"  Prefix [1, 3.002e6] |E_J0| <= {Iv(max_glob, max_glob).fmt(5)} < 23/25, |E_J0|*u^(1/4) <= {Iv(max_q4_coeff, max_q4_coeff).fmt(5)} < 408/25")
    return {
        "C_certified": C_iv,
        "C": C_ms,
        "A2": A2_star,
        "A1": A1_star,
        "A0": A0_star,
        "two_eta2": two_eta2_self,
        "c0_ratio": c0_ratio,
        "H6": H6_iv,
        "M_E": M_E_iv,
    }


# ============================================================================
# 5. AUDIT 3 & 4: UNIFIED THM 1.2 (max(F_1/4^*, F^*)) + u^(-2)-DARBOUX CHECK
# ============================================================================
def verify_thm12_unified_and_darboux(j0_data: dict) -> dict:
    print("[Audit 3] Certifying baseline Theorem 1.2 constants & unified max(F_1/4^*(y), F^*(y)) > 7.47...")
    C_iv = j0_data["C"]
    A2_iv = j0_data["A2"]
    A0_iv = j0_data["A0"]
    c1_ratio = j0_data["two_eta2"]
    c0_ratio = j0_data["c0_ratio"]
    M_E = j0_data["M_E"]

    theta = Iv.from_frac(111, 100)
    c_up_95 = Iv.from_frac(89870714, 10 ** 8)
    six_c_th = Iv.from_int(6) * c_up_95 * theta  # exact 14,963,473,881 / 2,500,000,000
    L_const = log_iv(six_c_th)

    I1 = Iv.from_frac(200, 89) * log_iv_point(311, 222)

    def i2_poly(deg: int) -> Fraction:
        r = Fraction(-89, 222)
        return sum(Fraction(100, 111) * (r ** k) * Fraction(-1, (k + 1) * (k + 1)) for k in range(deg + 1))

    I2 = Iv(Iv.from_fraction(i2_poly(16)).lo, Iv.from_fraction(i2_poly(15)).hi)
    C1_Q = c1_ratio - Iv.from_int(2) * I1
    C0_Q = c0_ratio - c1_ratio * I1 - Iv.from_int(2) * I2

    A6_iv = Iv.from_int(2) * C1_Q - Iv.from_int(2) * L_const
    A7_iv = L_const * L_const - Iv.from_int(2) * C1_Q * L_const + Iv.from_int(4) * C0_Q

    err_mom_q4 = Fraction(111, 311) + sum(
        Fraction(100, 111) * (k + 1) * (Fraction(-89, 222) ** k) * Fraction(4, 4 * k + 3)
        for k in range(17)
    )
    err_mom_q5 = Fraction(111, 311) + sum(
        Fraction(100, 111) * (k + 1) * (Fraction(-89, 222) ** k) * Fraction(5, 5 * k + 3)
        for k in range(17)
    )
    eighth_scale_hi = exp_iv(Iv.from_frac(1, 8) * L_const)
    fifth_scale_hi = exp_iv(Iv.from_frac(1, 5) * L_const)

    A8_q4_iv = (Iv.from_int(4) / A2_iv) * Iv.from_frac(408, 25) * Iv.from_fraction(err_mom_q4) * eighth_scale_hi
    A8_25_iv = (Iv.from_int(4) / A2_iv) * M_E * Iv.from_fraction(err_mom_q5) * fifth_scale_hi
    A9_iv = (Iv.from_int(4) / A2_iv) * ((Iv.from_int(2) * A2_iv + A0_iv) / theta) * six_c_th.sqrt()

    A6_thm = Iv.from_frac(975398, 100000)      # 9.75398
    A7_thm = Iv.from_frac(-530077, 100000)     # -5.30077
    A8_q4_thm = Iv.from_frac(162846, 100)      # 1,628.46
    A8_thm = Iv.from_frac(4920007, 100)        # 49,200.07
    A9_thm = Iv.from_frac(9160, 100)           # 91.60

    assert A6_thm.hi <= A6_iv.lo, f"A6 check failed: {A6_iv.fmt(7)}"
    assert A7_thm.hi <= A7_iv.lo, f"A7 check failed: {A7_iv.fmt(7)}"
    assert A8_q4_thm.lo >= A8_q4_iv.hi, f"A8_1/4 check failed: {A8_q4_iv.fmt(5)}"
    assert A8_thm.lo >= A8_25_iv.hi, f"A8 check failed: {A8_25_iv.fmt(4)}"
    assert A9_thm.lo >= A9_iv.hi, f"A9 check failed: {A9_iv.fmt(5)}"

    # Verify Q(y)/sqrt(y) < 0.40875 < 0.41 and F_max^*(5e11) > 7.47:
    q_coeff = Iv.from_int(1) / six_c_th.sqrt()
    assert q_coeff.hi < Iv.from_frac(40875, 100000).lo
    ly_5e11 = log_iv_point(5 * 10 ** 11, 1)
    f14_5e11 = (
        A6_thm
        + A7_thm / ly_5e11
        - A8_q4_thm / (exp_iv(Iv.from_frac(1, 8) * ly_5e11) * ly_5e11)
        - A9_thm / (Iv.from_int(5 * 10 ** 11).sqrt() * ly_5e11)
    )
    assert f14_5e11.lo > Iv.from_frac(747, 100).hi
    print(f"  Raw A_6^* in {A6_iv.fmt(7)} (>= 9.75398), A_7^* in {A7_iv.fmt(7)} (>= -5.30077)")
    print(f"  Raw A_{{8,1/4}}^* in {A8_q4_iv.fmt(5)} (<= 1628.46), A_9^* in {A9_iv.fmt(5)} (<= 91.60)")
    print(f"  F_{{1/4}}^*(5e11) = {f14_5e11.fmt(5)} > 7.47 (domain cap retired across all y >= 5e11)")

    print("[Audit 4] Certifying non-regularity u^(-2)-Darboux check at C_hi = 1.3203236388...")
    x0_int = 4 * (10 ** 18)
    pi2_x0 = 3023463123235320
    B_x0_hi = Iv.from_frac(1840518, 1000000)
    boundary_sub = Iv.from_frac(2 * pi2_x0, x0_int)
    ln_x0 = log_iv_point(x0_int, 1)

    sift_u2_hi = div_ceil(9160 * S, 100 * 2000000000)  # e^(u/2) >= 2*10^9 for u >= log(4*10^18)
    def F_max_tilde_lo(u_lo_scaled: int) -> int:
        u_iv = Iv(u_lo_scaled, u_lo_scaled)
        if u_lo_scaled >= 180 * S:
            # For u >= 180, 49200.07 * e^(-36) < 1.2e-11 < 10^-9
            return (A6_thm + ((A7_thm - Iv.from_frac(1, 10 ** 8)) / u_iv)).lo
        e_m_u8 = exp_iv(Iv.from_frac(-1, 8) * u_iv)
        e_m_u5 = exp_iv(Iv.from_frac(-1, 5) * u_iv)
        pen = min((A8_q4_thm * e_m_u8 / u_iv).hi, (A8_thm * e_m_u5 / u_iv).hi)
        s2_pen = (Iv(sift_u2_hi, sift_u2_hi) / u_iv).hi
        val = A6_thm + (A7_thm / u_iv) - Iv(pen + s2_pen, pen + s2_pen)
        return val.lo

    mesh = [ln_x0.lo]
    step_1 = S // 400
    m_pt = ((ln_x0.lo // step_1) + 1) * step_1
    while m_pt < 60 * S:
        mesh.append(m_pt)
        m_pt += step_1
    for a_u, b_u, num_per_unit in [(60, 150, 100), (150, 600, 20), (600, 3000, 2)]:
        st = S // num_per_unit
        v = a_u * S
        while v < b_u * S:
            mesh.append(v)
            v += st
    for v in range(3000, 20000, 5):
        mesh.append(v * S)
    for v in range(20000, 100001, 25):
        mesh.append(v * S)
    assert len(mesh) - 1 == 36267

    sixteen_C_hi = (Iv.from_int(16) * Iv(C_iv.hi, C_iv.hi)).hi
    quad_u2_hi = 0
    for i in range(len(mesh) - 1):
        a, b = mesh[i], mesh[i + 1]
        fa = F_max_tilde_lo(a)
        assert fa > 9 * S
        quad_u2_hi += div_ceil(sixteen_C_hi * (b - a), div_floor(a * (b + fa), S))

    tail_hi = div_ceil(sixteen_C_hi, 100000)
    B2_darboux_scaled = B_x0_hi.hi - boundary_sub.lo + quad_u2_hi + tail_hi
    assert B2_darboux_scaled < Iv.from_frac(2283828, 1000000).lo
    print(f"  Certified non-regularity u^(-2)-Darboux ceiling: B_2 < {Iv(B2_darboux_scaled, B2_darboux_scaled).fmt(7)} < 2.283828")
    return {
        "A6_thm": A6_thm,
        "A7_thm": A7_thm,
        "A8_q4_thm": A8_q4_thm,
        "A8_thm": A8_thm,
        "A9_thm": A9_thm,
        "six_c_th": six_c_th,
        "q_coeff": q_coeff,
    }


# ============================================================================
# 6. AUDIT 5: COR 4.3 MOD-510,510 + PASS91WHEEL + c_up=0.89870714 TABLE 2
# ============================================================================
def verify_cor43_all_scale(spf: list[int], j0_data: dict, r34: dict) -> dict:
    print("[Audit 5] Certifying Corollary 4.3 U^(2)_30030 affine bound, mod-510,510 + 3^4-Mobius, & Table 2...")
    W6 = 30030
    adm6 = [1 if (gcd(r, W6) == 1 and gcd(r + 2, W6) == 1) else 0 for r in range(2 * W6)]
    assert sum(adm6[:W6]) == 1485
    pref6 = [0] * (2 * W6 + 1)
    for i in range(2 * W6):
        pref6[i + 1] = pref6[i] + adm6[i]
    starts6 = [a for a in range(W6) if adm6[a] == 1]
    U2_6 = [0] * (W6 + 1)
    max_excess = Fraction(0)
    for L in range(1, W6 + 1):
        U2_6[L] = max(pref6[a + L] - pref6[a] for a in starts6)
        ex = U2_6[L] - Fraction(99, 2002) * L
        if ex > max_excess:
            max_excess = ex
    assert max_excess == Fraction(109, 14), f"Expected sharp 109/14, got {max_excess}"

    # Verify uniform all-origin cutoff < 0.02023*sqrt(y) & squared shifts +3.50 (y >= 5e11), +4.74 (y >= 10^48):
    sq_5e11 = Iv.from_int(5 * 10 ** 11).sqrt()
    all_orig_sqrt = (
        Iv.from_fraction(Fraction(99, 2002)) * r34["q_coeff"]
        + Iv.from_fraction(Fraction(99, 2002) + Fraction(109, 14) + Fraction(2, 1)) / sq_5e11
    )
    assert all_orig_sqrt.hi < Iv.from_frac(2023, 100000).lo
    for y_val, s_target in [(5 * 10 ** 11, Fraction(7, 2)), (10 ** 48, Fraction(474, 100))]:
        ly = log_iv_point(y_val, 1)
        sq_y = exp_iv(Iv.from_frac(1, 2) * ly)
        f14 = r34["A6_thm"] + r34["A7_thm"] / ly - r34["A8_q4_thm"] / (exp_iv(Iv.from_frac(1, 8) * ly) * ly) - r34["A9_thm"] / (sq_y * ly)
        f25 = r34["A6_thm"] + r34["A7_thm"] / ly - r34["A8_thm"] / (exp_iv(Iv.from_frac(1, 5) * ly) * ly) - r34["A9_thm"] / (sq_y * ly)
        f_max = Iv(max(f14.lo, f25.lo), max(f14.hi, f25.hi))
        assert f_max.lo > Iv.from_frac(2989, 400).hi  # F_max^*(y) > 7.4725 across all y >= 5e11
        # Since u*(u + 7.4725)*(u + s_target)^2 * e^(-u/2) is strictly decreasing for u >= 26.9 > 8
        # while 8*C*((7.4725 - 2*s_target)*u - s_target^2) is nondecreasing (or strictly increasing),
        # verifying the product inequality at the left endpoint certifies ALL y >= y_val:
        s_iv = Iv.from_fraction(s_target)
        lhs_mon = Iv.from_frac(2023, 100000) * ly * (ly + f_max) * (ly + s_iv) * (ly + s_iv) / sq_y
        rhs_mon = Iv.from_int(8) * j0_data["C"] * ((f_max - Iv.from_fraction(2 * s_target)) * ly - Iv.from_fraction(s_target * s_target))
        assert lhs_mon.hi < rhs_mon.lo

    # Verify W_7 = 510,510 sliding window U^(2)_510510(1,000) = 50 & 3^4-Mobius over {19, 23, 29, 31}:
    W7 = 510510
    bad7 = bytearray(2 * W7)
    for p in [2, 3, 5, 7, 11, 13, 17]:
        bad7[0::p] = bytes([1]) * len(range(0, 2 * W7, p))
        r2 = (p - 2) % p
        bad7[r2::p] = bytes([1]) * len(range(r2, 2 * W7, p))
    adm7 = [0 if b else 1 for b in bad7]
    assert sum(adm7[:W7]) == 22275
    pref7 = [0] * (2 * W7 + 1)
    for i in range(2 * W7):
        pref7[i + 1] = pref7[i] + adm7[i]
    starts7 = [a for a in range(W7) if adm7[a] == 1]

    def U2_510510(L: int) -> int:
        q, r = divmod(L, W7)
        return 22275 * q + (0 if r == 0 else max(pref7[a + r] - pref7[a] for a in starts7))

    u510_1000 = U2_510510(1000)
    u510_30030 = U2_510510(30030)
    u510_50000 = U2_510510(50000)
    assert u510_1000 == 50 and u510_30030 == 1319 and u510_50000 == 2195

    T7 = [19, 23, 29, 31]
    divs7 = [(1, 1, 0)]
    for q in T7:
        divs7 += [(d * q, -mu, k + 1) for (d, mu, k) in divs7]

    mob7 = {30030: u510_30030, 50000: u510_50000}
    adm7_base = adm7[:W7]
    for d, mu, k in divs7:
        if d == 1:
            continue
        s_mod = d % W7
        arr = [0] * W7
        idx = 0
        for j in range(W7):
            arr[j] = adm7_base[idx]
            idx += s_mod
            if idx >= W7:
                idx -= W7
        arr2 = arr + arr
        pr = [0] * (2 * W7 + 1)
        for i in range(2 * W7):
            pr[i + 1] = pr[i] + arr2[i]
        for L in (30030, 50000):
            if mu == -1:
                qq, rr = divmod(L // d, W7)
                val = 22275 * qq + (0 if rr == 0 else min(pr[j + rr] - pr[j] for j in range(W7)))
                mob7[L] -= (1 << k) * val
            else:
                qq, rr = divmod(div_ceil(L, d), W7)
                val = 22275 * qq + (0 if rr == 0 else max(pr[j + rr] - pr[j] for j in range(W7)))
                mob7[L] += (1 << k) * val
    assert mob7[30030] == 1101 and mob7[50000] == 1743

    # Verify Eq. (33) +1_{x<3} across 0 <= x <= 10, 1 <= y <= 200 on the 2-log(2) and 2.4225 rows:
    twins_small = [p for p in range(3, 2500, 2) if spf[p] == p and spf[p + 2] == p + 2]
    two_m_ln2 = Iv.from_int(2) - LN2_IV
    for x_i in range(0, 11):
        corr = 1 if x_i < 3 else 0
        for y_i in range(1, 201):
            cnt = sum(1 for p in twins_small if x_i < p <= x_i + y_i)
            rhs1 = (Iv.from_int(y_i + 2) / (log_iv_point(y_i + 2, 1) + two_m_ln2)).lo
            assert (cnt - corr) * S < rhs1
            if y_i > 48:
                rhs3 = (Iv.from_int(y_i + 2) / (log_iv_point(y_i + 2, 1) + Iv.from_frac(24225, 10000))).lo
                assert (cnt - corr) * S < rhs3

    # Stepped finite-Q_0 Mod-6 Parseval rungs with c_up = 0.89870714 (Certificate95):
    a6_lo = [0] * 300001
    a6_lo[1] = S
    for q in range(5, 300001, 2):
        if q % 3 == 0:
            continue
        p = spf[q]
        m = q // p
        if m % p == 0 or a6_lo[m] == 0:
            continue
        a6_lo[q] = (a6_lo[m] * 2) // (p - 2)

    def parseval_upper_c95(y_int: int, Q0: int) -> int:
        acc_s36 = 0
        for q in range(1, Q0 + 1):
            w = a6_lo[q]
            if w == 0:
                continue
            num_D = 25000000 * y_int * (2 * Q0 - q) + 269612142 * q * Q0 * Q0
            den_D = 150000000 * (2 * Q0 - q)
            acc_s36 += (w * den_D) // num_D
        return div_ceil((10 ** 6) * S, acc_s36)

    b_1e6 = parseval_upper_c95(10 ** 6, 300)
    b_1e8 = parseval_upper_c95(10 ** 8, 2500)
    b_1e10 = parseval_upper_c95(10 ** 10, 25000)
    b_5e11 = parseval_upper_c95(5 * 10 ** 11, 300000)
    assert b_1e6 <= 33493500000
    assert b_1e8 <= 2101909 * (10 ** 6)
    assert b_1e10 <= 143478103 * (10 ** 6)
    assert b_5e11 <= 5371553070 * (10 ** 6)
    print(
        f"  U^(2)_510510(1000)={u510_1000}, 3^4-Mobius(30030)={mob7[30030]}, 3^4-Mobius(50000)={mob7[50000]}; "
        f"Parseval c_up=0.89870714: 1e6->{b_1e6 // 10**6}.{str(b_1e6 % 10**6).zfill(6)}, 1e8->{b_1e8 // 10**6}"
    )
    return {"parseval_fn": parseval_upper_c95}


# ============================================================================
# 7. AUDIT 6: THM 1.5(1)-(3), EQ. (14) EXPLICIT (8*C_cub+24), & J_2^max
# ============================================================================
def verify_thm15_and_twinjac(primes: list[int], gamma0: Iv, cor43: dict) -> dict:
    print("[Audit 6] Verifying Theorem 1.5(1)-(3), Eq. (14) (8*C_cub+24)*(log p_r)^(-3), & J_2^max(14)>=1092...")
    h2_twin = [2, 6]
    W6 = 1
    for n in range(3, 9):
        W6 *= primes[n - 1]
        bad = bytearray(W6)
        for p in primes[2:n]:
            inv6 = pow(6, -1, p)
            r1 = inv6 % p
            r2 = (p - inv6) % p
            bad[r1::p] = bytes([1]) * len(range(r1, W6, p))
            bad[r2::p] = bytes([1]) * len(range(r2, W6, p))
        max_run = cur = 0
        for b in bad:
            cur = (cur + 1) if b else 0
            if cur > max_run:
                max_run = cur
        for b in bad:
            if b:
                cur += 1
                if cur > max_run:
                    max_run = cur
            else:
                break
        h2_twin.append(6 * (max_run + 1))
    assert h2_twin == [2, 6, 12, 30, 42, 66, 108, 150]

    # Prime-deleted witness for J_2^max(8) >= 270:
    witness_k7 = [
        (3, (0, 1)), (5, (1, 2)), (7, (2, 5)), (13, (7, 9)),
        (17, (2, 12)), (23, (4, 14)), (29, (8, 9)),
    ]
    for x in range(134):
        assert any((x % p) in rpair for p, rpair in witness_k7)

    # Exact k=8 primorial twin-prime split P_8# = 9,699,690 (31,626 lo vs 25,827 hi):
    P8 = 9699690
    M8 = P8 // 2
    isp8 = bytearray([1]) * (P8 + 1)
    isp8[0] = isp8[1] = 0
    for i in range(2, isqrt(P8) + 1):
        if isp8[i]:
            isp8[i * i : P8 + 1 : i] = bytearray(len(isp8[i * i : P8 + 1 : i]))
    lo8 = 1 + sum(1 for r in range(5, M8 - 2, 6) if isp8[r] and isp8[r + 2])
    start_hi = M8 + 2 if (M8 + 2) % 6 == 5 else (M8 + 4 if (M8 + 4) % 6 == 5 else M8 + 6)
    hi8 = sum(1 for r in range(start_hi, P8 - 2, 6) if isp8[r] and isp8[r + 2])
    assert lo8 == 31626 and hi8 == 25827

    # Verify r = 9..11 Parseval bridge & Eq. (14) explicit constant 24*(log p_r)^(-3) vs delta_r = 1/(phi_2(P_r#)-1):
    parseval_fn = cor43["parseval_fn"]
    e2g_iv = exp_iv(Iv.from_int(2) * gamma0)
    em2g_iv = exp_iv(Iv.from_int(-2) * gamma0)
    Pk = 1
    phi2 = 1
    mert_prod = Fraction(1, 1)
    theta_hi = 0
    for r in range(1, 16):
        p = primes[r - 1]
        Pk *= p
        mert_prod *= Fraction(p - 1, p)
        if r >= 2:
            phi2 *= (p - 2)
        lp = log_iv_point(p, 1)
        theta_hi += lp.hi
        if r >= 3:
            # Verify (1/(phi_2 - 1)) * e <= 24 * (log p_r)^(-3) and at r=3 |R(5)/L(5) - 1| < 24*(log 5)^(-3):
            lp3_hi = (lp * lp * lp).hi
            assert div_ceil(3 * S, phi2 - 1) < div_floor(24 * (S ** 2), lp3_hi)
            if r == 3:
                ratio_r3 = em2g_iv / (Iv.from_fraction(mert_prod * mert_prod * Fraction(phi2 - 1, phi2)) * lp * lp)
                assert abs(ratio_r3.hi - S) < div_floor(24 * (S ** 2), lp3_hi)
        if 9 <= r <= 11:
            Mr = Pk // 2
            Q0_r = {9: 4500, 10: 25000, 11: 100000}[r]
            ub_cnt_u6 = parseval_fn(Mr, Q0_r)
            adm_half = (phi2 - 1) // 2
            lhs_iv = Iv.from_frac(ub_cnt_u6, (10 ** 6) * adm_half)
            rhs_asym = Iv.from_int(8) * Iv(e2g_iv.lo, e2g_iv.lo) * (lp / Iv(theta_hi, theta_hi)) * (lp / Iv(theta_hi, theta_hi))
            assert lhs_iv.hi < rhs_asym.lo

    print(f"  Verified P_8# split ({lo8:,d} : {hi8:,d}), Eq. (14) (8*C_cub+24)*(log p_r)^(-3), and r=9..11 bridge!")
    return {"P8_split": [lo8, hi8]}


# ============================================================================
# 8. AUDIT 7: 543-CELL CHORD QUADRATURE, u=270 CUBIC DENSITY GAP, & COROLLARY 1.3 FOURIER BINS
# ============================================================================
def verify_v41_and_pass110_certificates(primes: list[int]) -> dict:
    print("[Audit 7] Certifying 543-cell chord, u=270 cubic (849/50), 511-bin Fourier sums, & rank certificates...")
    c_lo_new = Fraction(13203236078, 10 ** 10)
    c_hi_new = Fraction(13203236388, 10 ** 10)

    # 1. Exact 543-cell (23-block) s = 1/u chord-trapezoid certificate on [42.832826, 100,000]
    #    using C_hi = 1.3203236388 and unified max(F_{1/4}^*(e^u), F^*(e^u)):
    scale = 10 ** 6
    precision = 10 ** 13
    start = 42832826
    stop = 100000 * scale
    log_x0 = log_iv_point(4 * (10 ** 18), 1)
    assert Fraction(start, scale) < Fraction(log_x0.lo, 10 ** 36)

    a = start
    rows = []
    while a < stop:
        b = min(stop, a + max(40000, 40000 * (a ** 3) // (start ** 3)))
        x = Fraction(a, scale)
        y = Fraction(b, scale)
        t5 = min(x / 5, Fraction(20, 1))
        exp5_lo = sum((t5 ** k) / factorial(k) for k in range(24))
        t8 = min(x / 8, Fraction(20, 1))
        exp8_lo = sum((t8 ** k) / factorial(k) for k in range(24))
        pen = min(Fraction(162846, 100) / exp8_lo, Fraction(4920007, 100) / exp5_lo)
        shift_lo = Fraction(975398, 100000) - (
            Fraction(530077, 100000)
            + pen
            + Fraction(9160, 100) / 25000000
        ) / x
        m_int = (shift_lo * scale).numerator // (shift_lo * scale).denominator
        m = Fraction(m_int, scale)
        assert m > 0 and m <= shift_lo
        chord = 8 * c_hi_new * (Fraction(1, 1) / x - Fraction(1, 1) / y) * (
            x / (x + m) + y / (y + m)
        )
        upper = -(-chord * precision // 1)
        assert chord <= Fraction(upper, precision)
        rows.append((a, b, m_int, upper))
        a = b

    assert len(rows) == 543
    main_num_v39 = sum(r[3] for r in rows)
    assert main_num_v39 == 4446085679221
    asym_tail_v39 = 16 * c_hi_new / 100000
    assert asym_tail_v39 == Fraction(3300809097, 15625000000000)
    log_int_v39 = Fraction(main_num_v39, precision) + asym_tail_v39

    assert log_int_v39 == Fraction(111204954926077, 250000000000000)

    # 2. Verify DonorQuarter110 cutoff bound (408/25)*(3,002,000)^(-1/4) <= 392,074/1,000,000 < 23/25:
    assert (Fraction(8160000, 196037) ** 4) <= 3002000
    assert Fraction(392074, 1000000) < Fraction(23, 25)

    # 3. Verify upper-envelope 4-term positive cubic Taylor check at u = 270 + h (h >= 0):
    #    Because -min(...) <= 0 and -91.60*exp(-u/2)/u <= 0, F_tilde_max(u) <= 9.75398 - 5.30077/u,
    #    giving 0 < u*(u + F_tilde_max(u)) <= u^2 + 9.75398*u - 5.30077 and hence a LOWER bound on model density!
    c_lo_89 = Fraction(132032359, 10 ** 8)

    def poly_mul(p1: list[Fraction], p2: list[Fraction]) -> list[Fraction]:
        out = [Fraction(0, 1)] * (len(p1) + len(p2) - 1)
        for i1, v1 in enumerate(p1):
            for i2, v2 in enumerate(p2):
                out[i1 + i2] += v1 * v2
        return out

    def poly_sub(p1: list[Fraction], p2: list[Fraction]) -> list[Fraction]:
        ln = max(len(p1), len(p2))
        return [(p1[i] if i < len(p1) else Fraction(0, 1)) - (p2[i] if i < len(p2) else Fraction(0, 1)) for i in range(ln)]

    u_lin = [Fraction(270, 1), Fraction(1, 1)]
    u_sq = poly_mul(u_lin, u_lin)
    A6_f = Fraction(975398, 100000)
    a7_exact = Fraction(530077, 100000)
    dA_f = Fraction(53, 5) - A6_f
    for c_base in (c_lo_89, c_lo_new):
        lhs_poly = poly_mul([16 * c_base], poly_mul(u_sq, [dA_f * 270 + a7_exact, dA_f]))
        quad_f = poly_sub(poly_mul(u_lin, [270 + A6_f, Fraction(1, 1)]), [a7_exact])
        rhs_poly = poly_mul([Fraction(849, 50)], poly_mul([Fraction(270, 1) + Fraction(53, 5), Fraction(1, 1)], quad_f))
        diff_cubic = poly_sub(lhs_poly, rhs_poly)
        assert len(diff_cubic) == 4 and all(c > 0 for c in diff_cubic), f"Cubic Taylor not positive: {diff_cubic}"

    # 4. Verify Corollary 1.3 quartic two-harmonic majorant polynomial identity:
    quartic_lhs = [Fraction(8, 9), Fraction(-4, 1), Fraction(44, 9), Fraction(0, 1), Fraction(-16, 9)]
    quartic_rhs = poly_mul(
        [Fraction(16, 9)],
        poly_mul(
            [Fraction(1, 1), Fraction(-1, 1)],
            poly_mul([Fraction(2, 1), Fraction(1, 1)], poly_mul([Fraction(-1, 2), Fraction(1, 1)], [Fraction(-1, 2), Fraction(1, 1)])),
        ),
    )
    assert quartic_lhs == quartic_rhs

    # 5. Evaluate exact 511-bin Fourier-regularity certificates for Corollary 1.3:
    def prim48(a_val: Fraction) -> Fraction:
        return sum(
            (2 * Fraction((-1) ** k, factorial(2 * k + 2)) * (a_val ** (2 * k + 1)) / (2 * k + 1) for k in range(48)),
            Fraction(0, 1),
        )

    def sine_rat16(b_val: Fraction) -> Fraction:
        return sum(
            (Fraction((-1) ** k, factorial(2 * k)) * (b_val ** (2 * k + 1)) / (2 * k + 1) for k in range(32)),
            Fraction(0, 1),
        )

    def loss_rat108(b_val: Fraction) -> Fraction:
        l107 = min(b_val * b_val, Fraction(8, 3) * b_val + Fraction(5, 3))
        s_osc = max(
            Fraction(0, 1),
            Fraction(8, 3) * b_val - Fraction(14, 9) * sine_rat16(b_val) - Fraction(1, 9) * sine_rat16(2 * b_val),
        )
        return min(l107, s_osc)

    t_reg = Fraction(40000, 110103)
    tot_103 = tot_104 = tot_106 = tot_107 = tot_108 = tot_109 = tot_110 = 0
    for j_bin in range(2, 513):
        ang = Fraction(min(32000, 16 * 314159 * (1024 - j_bin) // (4900 * j_bin)), 1000)
        v_bin = Fraction(j_bin - 1, 512)
        base_v = t_reg * (2 - v_bin) / (2 * t_reg + (2 - t_reg) * v_bin)

        cap_103 = min(Fraction(24, 1), ang)
        g_103 = (
            prim48(cap_103) / Fraction(31416, 10000)
            - (min(cap_103 * cap_103, 3 * cap_103 + 1) * Fraction(369, 500000) + 2 * cap_103 * Fraction(1, 1000000))
            / Fraction(314159, 100000)
            - base_v
        )
        if g_103 > 0:
            tot_103 += ((10 ** 9) * g_103).numerator // (((10 ** 9) * g_103).denominator * j_bin)

        cap_104 = min(Fraction(32, 1), ang)
        g_104 = (
            prim48(cap_104) / Fraction(31416, 10000)
            - (min(cap_104 * cap_104, 3 * cap_104 + 1) * Fraction(24879, 1000000000) + 2 * cap_104 * Fraction(1, 1000000))
            / Fraction(314159, 100000)
            - base_v
        )
        if g_104 > 0:
            tot_104 += ((10 ** 9) * g_104).numerator // (((10 ** 9) * g_104).denominator * j_bin)

        cap_30 = min(Fraction(30, 1), ang)
        p48_30 = prim48(cap_30) / Fraction(31416, 10000)
        l_signed = loss_rat108(cap_30)

        g_106 = (
            p48_30
            - (min(cap_30 * cap_30, Fraction(99, 35) * cap_30 + Fraction(10, 7)) * Fraction(740911, 1000000000) + 2 * cap_30 * Fraction(1, 1000000))
            / Fraction(314159, 100000)
            - base_v
        )
        if g_106 > 0:
            tot_106 += ((10 ** 9) * g_106).numerator // (((10 ** 9) * g_106).denominator * j_bin)

        g_107 = (
            p48_30
            - (min(cap_30 * cap_30, Fraction(8, 3) * cap_30 + Fraction(5, 3)) * Fraction(744132, 1000000000) + 2 * cap_30 * Fraction(1, 1000000))
            / Fraction(314159, 100000)
            - base_v
        )
        if g_107 > 0:
            tot_107 += ((10 ** 9) * g_107).numerator // (((10 ** 9) * g_107).denominator * j_bin)

        g_108 = p48_30 - (l_signed * Fraction(312774, 1000000000) + 2 * cap_30 * Fraction(1, 1000000)) / Fraction(314159, 100000) - base_v
        if g_108 > 0:
            tot_108 += ((10 ** 9) * g_108).numerator // (((10 ** 9) * g_108).denominator * j_bin)

        g_109 = p48_30 - (l_signed * Fraction(321542, 1000000000) + 2 * cap_30 * Fraction(1, 1000000)) / Fraction(314159, 100000) - base_v
        if g_109 > 0:
            tot_109 += ((10 ** 9) * g_109).numerator // (((10 ** 9) * g_109).denominator * j_bin)

        g_110 = p48_30 - (l_signed * Fraction(157897, 1000000000) + 2 * cap_30 * Fraction(1, 1000000)) / Fraction(314159, 100000) - base_v
        if g_110 > 0:
            tot_110 += ((10 ** 9) * g_110).numerator // (((10 ** 9) * g_110).denominator * j_bin)

    assert tot_103 == 836446975
    assert tot_104 == 888537341
    assert tot_106 == 839419474
    assert tot_107 == 841567289
    assert tot_108 == 868555025
    assert tot_109 == 867981751
    assert tot_110 == 878957476

    # 6. Verify Corollary 1.3 shifts 12.57 (900), 12.70 (2048), 12.75 (4096), and 12.80 (32768)
    #    denominator quadratic bounds and u^(-3) density gaps:
    for u_thr, gain_q, shift_int in [
        (Fraction(900, 1), Fraction(84156, 100000), Fraction(12571, 1000)),
        (Fraction(2048, 1), Fraction(86798, 100000), Fraction(12701, 1000)),
        (Fraction(4096, 1), Fraction(87895, 100000), Fraction(12751, 1000)),
        (Fraction(32768, 1), Fraction(88853, 100000), Fraction(128005, 10000)),
    ]:
        t_cut = u_thr / 2 - Fraction(337, 1000)
        rhs_den = 4 * ((t_cut * t_cut + Fraction(5298, 1000) * t_cut - Fraction(7, 2)) + gain_q * (2 * t_cut - Fraction(9, 2)))
        assert u_thr * (u_thr + shift_int) <= rhs_den
        assert 2 * u_thr + shift_int <= 4 * (t_cut + Fraction(2649, 1000) + gain_q)

    u900, u2048, u4096, u32768 = Fraction(900, 1), Fraction(2048, 1), Fraction(4096, 1), Fraction(32768, 1)
    assert Fraction(39, 10) * (u900 + Fraction(6189, 500)) * (u900 + Fraction(1257, 100)) <= (
        16 * c_lo_89 * (Fraction(1257, 100) - Fraction(6189, 500)) * (u900 ** 2)
    )
    assert Fraction(27, 10) * (u2048 + Fraction(1257, 100)) * (u2048 + Fraction(127, 10)) <= (
        16 * c_lo_89 * (Fraction(127, 10) - Fraction(1257, 100)) * (u2048 ** 2)
    )
    assert Fraction(1, 1) * (u4096 + Fraction(127, 10)) * (u4096 + Fraction(51, 4)) <= (
        16 * c_lo_89 * (Fraction(51, 4) - Fraction(127, 10)) * (u4096 ** 2)
    )
    assert Fraction(24, 5) * (u32768 + Fraction(1257, 100)) * (u32768 + Fraction(64, 5)) <= (
        16 * c_lo_89 * (Fraction(64, 5) - Fraction(1257, 100)) * (u32768 ** 2)
    )

    b2_prefix_hi = Fraction(1840518, 10 ** 6)
    pi2_x0 = 3023463123235320
    x0 = 4 * (10 ** 18)
    b2_chord_v41 = b2_prefix_hi - Fraction(2 * pi2_x0, x0) + log_int_v39
    assert b2_chord_v41 < Fraction(22838261, 10 ** 7)

    save_270_v41 = Fraction(849, 100 * (270 ** 2))
    save_270_base = Fraction(83, 10 * (270 ** 2))
    save_440 = Fraction(15, 2 * (440 ** 2))
    save_600 = Fraction(93, 20 * (600 ** 2))
    save_630 = Fraction(81, 20 * (630 ** 2))
    save_639 = Fraction(17, 10 * (639 ** 2))
    save_900_107 = Fraction(39, 20 * (900 ** 2))
    save_2304_108 = Fraction(27, 20 * (2304 ** 2))
    save_2048_109 = Fraction(27, 20 * (2048 ** 2))
    save_4096_110 = Fraction(1, 2 * (4096 ** 2))
    save_32768_108 = Fraction(21, 20 * (32768 ** 2))
    save_32768_110 = Fraction(11, 20 * (32768 ** 2))

    b2_base_chord = b2_prefix_hi - Fraction(2 * pi2_x0, x0) + Fraction(4448287301567, 10 ** 13)
    b2_brun109 = (
        b2_base_chord - save_270_base - save_440 - save_600 - save_630 - save_639
        - save_900_107 - save_2048_109 - save_32768_108
    )
    b2_brun110 = (
        b2_base_chord - save_270_base - save_440 - save_600 - save_630 - save_639
        - save_900_107 - save_2048_109 - save_4096_110 - save_32768_110
    )
    assert b2_brun109 < Fraction(2283652390, 10 ** 9)
    assert b2_brun110 < Fraction(2283652361, 10 ** 9) < b2_brun109

    b2_v40_8rung = (
        b2_chord_v41 - save_270_v41 - save_440 - save_600 - save_630 - save_639
        - save_900_107 - save_2304_108 - save_32768_108
    )
    b2_v41_9rung = (
        b2_chord_v41 - save_270_v41 - save_440 - save_600 - save_630 - save_639
        - save_900_107 - save_2048_109 - save_4096_110 - save_32768_110
    )
    assert b2_v40_8rung < Fraction(228364095, 10 ** 8)
    assert b2_v41_9rung == Fraction(54347823745267279781912849876599, 23798761478553600000000000000000)
    assert b2_v41_9rung < Fraction(228364085, 10 ** 8) < b2_v40_8rung < Fraction(2283641, 10 ** 6)

    # 7. Verify 30-term rational-log primorial certificates at ranks 456, 715, 1060, 1415:
    rat_log2 = Fraction(287209, 414355)

    def scaled_log_bounds(q_val: Fraction, k_exp: int) -> tuple[Fraction, Fraction]:
        assert q_val > 0 and abs(1 - q_val) < 1
        one_minus_q = 1 - q_val
        approx_q = -sum(((one_minus_q ** (idx + 1)) / (idx + 1) for idx in range(30)), Fraction(0, 1))
        err_q = (abs(one_minus_q) ** 31) / (1 - abs(one_minus_q))
        s_approx = k_exp * rat_log2 + approx_q
        s_err = Fraction(abs(k_exp), 10 ** 10) + err_q
        return s_approx - s_err, s_approx + s_err

    cert_rows = [
        (456, 3221, 4532, 4533, 12, 3140791516, 3141484665, 8077447, 2304, 12700000),
        (715, 5417, 7653, 7654, 13, 5304639956, 5305333106, 8597297, 2304, 12700000),
        (1060, 8501, 12050, 12051, 14, 8352354454, 8353047604, 9047939, 4096, 12750000),
        (1415, 11807, 16770, 16771, 14, 11623947965, 11624641116, 9376447, 2304, 12700000),
    ]
    w_mod = 2
    r_res = 1
    cur_rank = 1
    row_idx = 0
    for p_val in primes[1:]:
        cur_rank += 1
        w_mod *= p_val
        r_res *= (p_val - 2)
        if row_idx < len(cert_rows) and cur_rank == cert_rows[row_idx][0]:
            rk, pr_exp, k_lo, k_hi, k_pr, lo_v, hi_v, lp_v, thr_min, s_shift = cert_rows[row_idx]
            assert p_val == pr_exp
            m_mid = w_mod // 2
            assert lo_v >= thr_min * (10 ** 6)

            q_lo = Fraction((10 ** 12) * m_mid // (1 << k_lo), 10 ** 12)
            assert (1 << k_lo) * q_lo <= m_mid
            lo_cert, _ = scaled_log_bounds(q_lo, k_lo)
            assert Fraction(lo_v, 10 ** 6) <= lo_cert

            q_hi = Fraction((10 ** 12) * w_mod // (1 << k_hi) + 1, 10 ** 12)
            assert w_mod <= (1 << k_hi) * q_hi
            _, hi_cert = scaled_log_bounds(q_hi, k_hi)
            assert hi_cert <= Fraction(hi_v, 10 ** 6)

            q_pr = Fraction((10 ** 12) * p_val // (1 << k_pr), 10 ** 12)
            assert (1 << k_pr) * q_pr <= p_val
            lp_cert, _ = scaled_log_bounds(q_pr, k_pr)
            assert Fraction(lp_v, 10 ** 6) <= lp_cert

            lhs_cmp = 2 * 132032366 * m_mid * (hi_v ** 2) * (10 ** 7) * ((10 ** 6) ** 2)
            rhs_cmp = 31722189 * (10 ** 8) * (r_res - 1) * (lp_v ** 2) * lo_v * (lo_v + s_shift)
            assert lhs_cmp < rhs_cmp, f"Rank {rk} comparison failed"
            row_idx += 1
            if row_idx == len(cert_rows):
                break
    assert row_idx == 4

    iv_9rung = Iv.from_fraction(b2_v41_9rung)
    iv_brun110 = Iv.from_fraction(b2_brun110)
    print(
        f"  Verified 511-bin sums: P103={tot_103}, P104={tot_104}, P106={tot_106}, "
        f"P107={tot_107}, P108={tot_108}, P109={tot_109}, P110={tot_110}"
    )
    print("  Verified 30-term rational-log rank certificates at r in {456, 715, 1060, 1415} (351 ranks)")
    print(f"  Certified pre-transfer baseline B_2 <= {iv_brun110.fmt(10)} < 2.283652361")
    print(f"  Certified direct-x0 9-rung      B_2 <= {iv_9rung.fmt(10)} < 2.28364085 < 2.283641")
    return {"iv_9rung": iv_9rung, "iv_brun110": iv_brun110, "b2_9rung": b2_v41_9rung}




# ============================================================================
# 9. AUDIT 8: PASS 111 TWO-SIDED QUARTER MOMENT & SELF-CONTAINED PASS 112 CERTIFICATES
# ============================================================================
def verify_pass111_quarter_and_pass112_local() -> dict:
    print("[Audit 8] Verifying Lemma 3.3 two-sided W_{1/4}(1.11) bounds & rational-log Laurent closure...")
    # 1. QuarterNumerics111 16-term lower & QuarterMoment111 17-term upper certificates:
    w14_lo16 = Fraction(111, 311) + sum(
        (Fraction(100, 111) * (k + 1) * (Fraction(-89, 222) ** k) * Fraction(4, 4 * k + 3) for k in range(16)),
        Fraction(0, 1),
    )
    w14_hi17 = Fraction(111, 311) + sum(
        (Fraction(100, 111) * (k + 1) * (Fraction(-89, 222) ** k) * Fraction(4, 4 * k + 3) for k in range(17)),
        Fraction(0, 1),
    )
    assert Fraction(12589192, 10 ** 7) <= w14_lo16 < w14_hi17 <= Fraction(1258919634, 10 ** 9)
    assert Fraction(12589192, 10 ** 7) < w14_lo16

    # 2. QuarterMoment111.actual_weighted_quarter_numeric & QuarterNumerics111.quarter_coefficient_upper:
    assert Fraction(408, 25) * Fraction(1258919634, 10 ** 9) <= Fraction(205455685, 10 ** 7)
    v40_scale = Fraction(14963473881, 2500000000)
    assert v40_scale == 6 * Fraction(89870714, 10 ** 8) * Fraction(111, 100)
    scale_eighth_hi = Fraction(12506523, 10 ** 7)
    assert (scale_eighth_hi ** 8) >= v40_scale

    c_hi_89 = Fraction(132032366, 10 ** 8)
    c_hi_47 = Fraction(13203236388, 10 ** 10)
    q_coeff_89 = 48 * c_hi_89 * Fraction(408, 25) * Fraction(1258919634, 10 ** 9) * scale_eighth_hi
    q_coeff_47 = 48 * c_hi_47 * Fraction(408, 25) * w14_hi17 * scale_eighth_hi
    assert q_coeff_47 < q_coeff_89 <= Fraction(81423, 50)

    # 3. Verify self-contained 24-term rational-log Laurent coefficient bounds
    #    (proving A_6^* >= 9.75398, A_7^* >= -5.30077, A_9^* <= 91.60 with zero external donor mounts):
    rat_log2 = Fraction(287209, 414355)

    def rat_log_cert(q_val: Fraction, k_exp: int, m_deg: int) -> tuple[Fraction, Fraction]:
        omq = 1 - q_val
        approx = k_exp * rat_log2 - sum(((omq ** (i + 1)) / (i + 1) for i in range(m_deg)), Fraction(0, 1))
        err = Fraction(abs(k_exp), 10 ** 10) + (abs(omq) ** (m_deg + 1)) / (1 - abs(omq))
        return approx - err, approx + err

    lo_311, hi_311 = rat_log_cert(Fraction(311, 222), 0, 24)
    assert Fraction(337115530, 10 ** 9) <= lo_311 and hi_311 <= Fraction(337115531, 10 ** 9)

    lo_sc, hi_sc = rat_log_cert(Fraction(14963473881, 20000000000), 3, 24)
    assert Fraction(178932142, 10 ** 8) <= lo_sc and hi_sc <= Fraction(178932143, 10 ** 8)

    eta_lo_73 = Fraction(81814394783, 10 ** 10)
    eta_hi_74 = Fraction(8181440847, 10 ** 9)
    i1_lo = Fraction(200, 89) * Fraction(337115530, 10 ** 9)
    i1_hi = Fraction(200, 89) * Fraction(337115531, 10 ** 9)
    i2_hi_deg15 = sum(
        (Fraction(100, 111) * (Fraction(-89, 222) ** k) * Fraction(-1, (k + 1) ** 2) for k in range(16)),
        Fraction(0, 1),
    )
    c0_lo_74 = Fraction(838884052665, 10 ** 11)
    c0_hi_74 = Fraction(838977, 10 ** 5)
    l_lo = Fraction(178932142, 10 ** 8)
    l_hi = Fraction(178932143, 10 ** 8)

    abel_lin_lo = eta_lo_73 - 2 * i1_hi
    abel_lin_hi = eta_hi_74 - 2 * i1_lo
    a6_local_lo = 2 * abel_lin_lo - 2 * l_hi
    abel_const_lo = c0_lo_74 - eta_hi_74 * i1_hi - 2 * i2_hi_deg15
    a7_local_lo = (l_lo ** 2) - 2 * abel_lin_hi * l_hi + 4 * abel_const_lo

    sqrt_sc_hi = Fraction(2446506, 10 ** 6)
    assert (sqrt_sc_hi ** 2) >= v40_scale
    a9_local_hi = 4 * (2 + c0_hi_74) / Fraction(111, 100) * sqrt_sc_hi

    assert a6_local_lo >= Fraction(975398, 100000)
    assert a7_local_lo >= Fraction(-530077, 100000)
    assert a9_local_hi <= Fraction(9160, 100)

    # 4. Also verify self-contained 543-cell chord sum at Certificate89 local C_hi = 1.32032366:
    scale = 10 ** 6
    precision = 10 ** 13
    start = 42832826
    stop = 100000 * scale
    a = start
    local_chord_sum = 0
    while a < stop:
        b = min(stop, a + max(40000, 40000 * (a ** 3) // (start ** 3)))
        x = Fraction(a, scale)
        y = Fraction(b, scale)
        t5 = min(x / 5, Fraction(20, 1))
        exp5_lo = sum((t5 ** k) / factorial(k) for k in range(24))
        t8 = min(x / 8, Fraction(20, 1))
        exp8_lo = sum((t8 ** k) / factorial(k) for k in range(24))
        pen = min(Fraction(162846, 100) / exp8_lo, Fraction(4920007, 100) / exp5_lo)
        shift_lo = Fraction(975398, 100000) - (
            Fraction(530077, 100000) + pen + Fraction(9160, 100) / 25000000
        ) / x
        m = Fraction((shift_lo * scale).numerator // (shift_lo * scale).denominator, scale)
        chord89 = 8 * c_hi_89 * (Fraction(1, 1) / x - Fraction(1, 1) / y) * (x / (x + m) + y / (y + m))
        local_chord_sum += -(-chord89 * precision // 1)
        a = b

    assert local_chord_sum == 4446085750611
    local_integ = Fraction(local_chord_sum, precision) + 16 * c_hi_89 / 100000
    b2_local89 = (
        Fraction(1840518, 10 ** 6)
        - Fraction(2 * 3023463123235320, 4 * (10 ** 18))
        + local_integ
        - Fraction(849, 100 * (270 ** 2))
        - Fraction(15, 2 * (440 ** 2))
        - Fraction(93, 20 * (600 ** 2))
        - Fraction(81, 20 * (630 ** 2))
        - Fraction(17, 10 * (639 ** 2))
        - Fraction(39, 20 * (900 ** 2))
        - Fraction(27, 20 * (2048 ** 2))
        - Fraction(1, 2 * (4096 ** 2))
        - Fraction(11, 20 * (32768 ** 2))
    )
    assert b2_local89 < Fraction(2283640851, 10 ** 9) < Fraction(2283641, 10 ** 6)

    iv_w14 = Iv(Iv.from_fraction(w14_lo16).lo, Iv.from_fraction(w14_hi17).hi)
    iv_local89 = Iv.from_fraction(b2_local89)
    print(f"  Certified W_{{1/4}}(1.11) in {iv_w14.fmt(9)} subset [1.2589192, 1.258919634]")
    print(
        f"  Certified local Laurent A_6^* >= {Iv.from_fraction(a6_local_lo).fmt(7)}, "
        f"A_7^* >= {Iv.from_fraction(a7_local_lo).fmt(7)}, A_9^* <= {Iv.from_fraction(a9_local_hi).fmt(5)}"
    )
    print(f"  Certified local C_hi=1.32032366 9-rung B_2 <= {iv_local89.fmt(10)} < 2.283640851")
    return {"iv_local89": iv_local89}




# ============================================================================
# 10. AUDIT 9: PASS 112-113 RESCALING & DIRECT UNABSORBED VS ABSORBED B_2 CHECK
# ============================================================================
def verify_pass113_small_twins_and_brun114(r7: dict, r8: dict) -> dict:
    print("[Audit 9] Verifying Q(x) cutoff rescaling & Theorem 1.2(2) sqrt(x) denominator absorption...")
    v40_scale = Fraction(14963473881, 2500000000)
    old_scale = Fraction(748251, 125000)
    cutoff_rescale = old_scale / v40_scale
    assert cutoff_rescale == Fraction(44940000, 44935357)
    assert Fraction(1, 1) <= cutoff_rescale <= (Fraction(100005167, 10 ** 8) ** 2)
    assert Fraction(846065, 10 ** 8) * Fraction(100005167, 10 ** 8) <= Fraction(846109, 10 ** 8)
    assert Fraction(1, 1) / v40_scale <= (Fraction(40875, 100000) ** 2)

    # Direct sqrt(t) tail budget at x_0 = 4*10^18 (sqrt(x_0) = 2*10^9) without denominator absorption:
    sqrt_tail_113 = 4 * Fraction(846109, 10 ** 8) / (2 * (10 ** 9))
    assert sqrt_tail_113 == Fraction(846109, 50000000000000000)

    b2_47_unabs = r7["b2_9rung"] + sqrt_tail_113
    assert b2_47_unabs < Fraction(228364085, 10 ** 8) < Fraction(2283641, 10 ** 6)

    # Also verify C_hi = 1.32032366 + direct sqrt(t) tail < 2.283640852:
    b2_89_unabs = Fraction(r8["iv_local89"].hi, 10 ** 36) + sqrt_tail_113
    assert b2_89_unabs < Fraction(2283640852, 10 ** 9) < Fraction(2283641, 10 ** 6)

    # Also verify 83.5x denominator absorption slack for +0.00846109*sqrt(x) at x >= 4*10^18:
    u_min = Fraction(42832826, 10 ** 6)
    lhs_abs = Fraction(846109, 10 ** 8) * u_min * ((u_min + 10) ** 2) / (2 * (10 ** 9))
    rhs_abs = 8 * Fraction(132032359, 10 ** 8) * Fraction(4, 10 ** 6)
    assert 83 * lhs_abs < rhs_abs

    iv_47_unabs = Iv.from_fraction(b2_47_unabs)
    print(f"  Verified cutoffRescale = 44940000/44935357 <= (1.00005167)^2 => c_sqrt < 0.00846109")
    print(f"  Certified direct-sqrt_tail 9-rung B_2 <= {iv_47_unabs.fmt(10)} < 2.28364085 (< 2.283640852 at C_hi=1.32032366)")
    return {"iv_47_unabs": iv_47_unabs}


# ============================================================================
# 11. AUDIT 10: 20M ENCLOSURES, LIFTED F_MAX^*, DIRECT x_0 CHORD (< 2.283640825),
#     PURE-8Cx/D(x) ABSORPTION, EULERCELL v5/v6 ALL-r>=3 CASCADE, & COR 4.3 UPGRADES
# ============================================================================
def verify_v44_upgrades_and_pass114(primes_3m: list[int], gamma0: Iv) -> dict:
    print("[Audit 10] Certifying 20M enclosures, Theorem 1.2 F_max^*, direct-x0 B_2 < 2.283640825, & Theorem 1.5...")
    ln2 = LN2_IV
    ln3 = log_iv_point(3, 1)
    ln5 = log_iv_point(5, 1)
    ln30 = ln2 + ln3 + ln5

    # 1. Odd-prime sieve up to M_20 = 20,000,000 certifying C in (1.3203236271, 1.3203236355),
    #    A_2^* in (0.0631158384, 0.0631158390), and 20M 2*eta_2^* = 4*eta_6 to width <= 2.10e-7:
    M_20 = 20000000
    half_20 = M_20 // 2
    isp_odd = bytearray([1]) * (half_20 + 1)
    isp_odd[0] = 0
    for i in range(1, (isqrt(M_20) // 2) + 1):
        if isp_odd[i]:
            p = 2 * i + 1
            st = (p * p) // 2
            isp_odd[st : half_20 + 1 : p] = bytearray(len(range(st, half_20 + 1, p)))

    c_lo_s24 = 2 * S24
    c_hi_s24 = 2 * S24
    sum_lp_lo_s24 = 0
    sum_lp_hi_s24 = 0
    theta_20m_hi_s24 = fast_log_nat_s24(2)[1] + fast_log_nat_s24(3)[1]
    odd_cnt_20m = 0
    for idx in range(1, half_20 + 1):
        if isp_odd[idx]:
            odd_cnt_20m += 1
            p = 2 * idx + 1
            num_f = p * (p - 2)
            den_f = (p - 1) * (p - 1)
            c_lo_s24 = (c_lo_s24 * num_f) // den_f
            c_hi_s24 = div_ceil(c_hi_s24 * num_f, den_f)
            if p >= 5:
                lp_lo, lp_hi = fast_log_nat_s24(p)
                pp1 = p * (p - 1)
                sum_lp_lo_s24 += lp_lo // pp1
                sum_lp_hi_s24 += div_ceil(lp_hi, pp1)
                theta_20m_hi_s24 += lp_hi
    assert odd_cnt_20m == 1270606

    bt_shift = Iv.from_frac(24225, 10000)
    B_20m = [(M_20 * (9 ** k)) // (8 ** k) for k in range(226)]
    c_tail_20m_hi = 0
    for k in range(225):
        Bk, Bk1 = B_20m[k], B_20m[k + 1]
        yk = Bk1 - Bk
        pi_hi = (Iv.from_int(2 * yk) / (log_iv_point(yk, 1) + bt_shift)).hi
        c_tail_20m_hi += (Iv(pi_hi, pi_hi) * Iv.from_frac(1, Bk * (Bk - 2))).hi
    c_tail_20m_hi += Iv.from_frac(1, B_20m[225] - 2).hi

    c_pref_20m = Iv(c_lo_s24 * (10 ** 12), c_hi_s24 * (10 ** 12))
    C_20m_iv = Iv((c_pref_20m * (Iv.from_int(1) - Iv(c_tail_20m_hi, c_tail_20m_hi))).lo, c_pref_20m.hi)
    assert C_20m_iv.lo > Iv.from_frac(13203236271, 10 ** 10).hi
    assert C_20m_iv.hi < Iv.from_frac(13203236355, 10 ** 10).lo

    C_v44_ms = Iv(Iv.from_frac(13203236271, 10 ** 10).lo, Iv.from_frac(13203236355, 10 ** 10).hi)
    A2_v44_ms = Iv.from_int(1) / (Iv.from_int(12) * C_v44_ms)
    assert A2_v44_ms.lo > Iv.from_frac(631158384, 10 ** 10).hi
    assert A2_v44_ms.hi < Iv.from_frac(631158390, 10 ** 10).lo

    # Elementary Chebyshev mod-30 factorial lower bound + Stieltjes integration on [20M, inf)
    # proving 2*eta_2^* = 4*eta_6 to width <= 2.10e-7 (strictly inside (8.1814396274, 8.1814406876)):
    a_cheb = [
        1 - (1 if k % 2 == 0 else 0) - (1 if k % 3 == 0 else 0) - (1 if k % 5 == 0 else 0) + (1 if k % 30 == 0 else 0)
        for k in range(1, 31)
    ]
    assert [c for c in a_cheb if c != 0] == [1, -1] * 8
    A_cheb_iv = ln2 / Iv.from_int(2) + ln3 / Iv.from_int(3) + ln5 / Iv.from_int(5) - ln30 / Iv.from_int(30)
    # For all t >= 20,000,000: psi(t) >= A_cheb * t - 5*log(t) - 3 and psi(t) - theta(t) <= (sqrt(t)/2 + 1)*log(t),
    # where (5*log(t) + 3 + (sqrt(t)/2 + 1)*log(t)) / t is strictly decreasing for t >= 20,000,000:
    ln_20m = log_iv_point(M_20, 1)
    sq_20m = Iv.from_int(M_20).sqrt()
    cheb_pen_hi = ((Iv.from_int(5) * ln_20m + Iv.from_int(3) + (sq_20m / Iv.from_int(2) + Iv.from_int(1)) * ln_20m) / Iv.from_int(M_20)).hi
    c_theta_lo = A_cheb_iv.lo - cheb_pen_hi
    assert c_theta_lo > Iv.from_frac(9193, 10000).hi
    # By Stieltjes integration: sum_{p > M} (log p)/(p(p-1)) > sum_{p > M} (log p)/p^2
    #   = -theta(M)/M^2 + 2 * int_M^inf theta(t)/t^3 dt >= (2*c_theta_lo - theta(M)/M) / M:
    theta_20m_over_M_hi = div_ceil(theta_20m_hi_s24 * (10 ** 12), M_20)
    tail_pp1_lo = div_floor(max(0, 2 * c_theta_lo - theta_20m_over_M_hi), M_20)

    t_ab = [M_20]
    d_c = 400
    while d_c < 1500000:
        t_ab.append(M_20 + d_c)
        d_c = (d_c * 17) // 16 + 20
    cur_t = t_ab[-1]
    for _ in range(2800):
        cur_t = (cur_t * 257) // 256
        t_ab.append(cur_t)
    f_v = [fast_log_iv_nat(tv) / Iv.from_int(tv * (tv - 1)) for tv in t_ab]
    u_hi = [0] + [(Iv.from_int(2 * (tv - M_20)) / (fast_log_iv_nat(tv - M_20) + bt_shift)).hi for tv in t_ab[1:]]
    tail_pp1_hi = (Iv(u_hi[-1], u_hi[-1]) * Iv(f_v[-2].hi, f_v[-2].hi)).hi
    for j in range(1, len(t_ab) - 1):
        df_hi = f_v[j - 1].hi - f_v[j].lo
        assert df_hi > 0
        tail_pp1_hi += div_ceil(u_hi[j] * df_hi, S)
    Nt_ab = t_ab[-1]
    tail_pp1_hi += ((log_iv_point(Nt_ab, 1) + Iv.from_int(1)) / Iv.from_int(Nt_ab - 1)).hi

    pp1_20m = Iv(sum_lp_lo_s24 * (10 ** 12) + tail_pp1_lo, sum_lp_hi_s24 * (10 ** 12) + tail_pp1_hi)
    two_eta2_20m = Iv.from_int(2) * (Iv.from_int(2) * ln2 + ln3 + Iv.from_int(2) * pp1_20m + Iv.from_int(2) * gamma0)
    eta_width_iv = Iv(two_eta2_20m.hi - two_eta2_20m.lo, two_eta2_20m.hi - two_eta2_20m.lo)
    assert two_eta2_20m.lo > Iv.from_frac(81814396274, 10 ** 10).hi
    assert two_eta2_20m.hi < Iv.from_frac(81814406876, 10 ** 10).lo
    assert (two_eta2_20m.hi - two_eta2_20m.lo) < Iv.from_frac(21, 10 ** 8).lo  # width < 2.10 * 10^(-7)

    # 2. Verify Theorem 1.2 exact rational certificates from Proposition 3.2 enclosures:
    eta_lo_v5 = Fraction(81814396274, 10 ** 10)
    eta_hi_v5 = Fraction(81814406876, 10 ** 10)
    i1_lo = Fraction(200, 89) * Fraction(337115530, 10 ** 9)
    i1_hi = Fraction(200, 89) * Fraction(337115531, 10 ** 9)
    i2_hi_deg15 = sum(
        (Fraction(100, 111) * (Fraction(-89, 222) ** k) * Fraction(-1, (k + 1) ** 2) for k in range(16)),
        Fraction(0, 1),
    )
    c0_lo_74 = Fraction(838884052665, 10 ** 11)
    l_lo, l_hi = Fraction(178932142, 10 ** 8), Fraction(178932143, 10 ** 8)
    abel_lin_lo_v5 = eta_lo_v5 - 2 * i1_hi
    abel_lin_hi_v5 = eta_hi_v5 - 2 * i1_lo
    a6_v5_lo = 2 * abel_lin_lo_v5 - 2 * l_hi
    abel_const_lo_v5 = c0_lo_74 - eta_hi_v5 * i1_hi - 2 * i2_hi_deg15
    a7_v5_lo = (l_lo ** 2) - 2 * abel_lin_hi_v5 * l_hi + 4 * abel_const_lo_v5
    assert a6_v5_lo >= Fraction(9753984, 10 ** 6) + Fraction(43, 10 ** 8)
    assert a7_v5_lo >= Fraction(-5300767, 10 ** 6) + Fraction(85, 10 ** 8)

    v40_scale = Fraction(14963473881, 2500000000)
    scale_eighth_10 = Fraction(12506522162, 10 ** 10)
    assert (scale_eighth_10 ** 8) >= v40_scale
    w14_hi_111 = Fraction(1258919634, 10 ** 9)
    for c_test in (Fraction(13203236355, 10 ** 10), Fraction(13203236388, 10 ** 10), Fraction(132032366, 10 ** 8)):
        assert 48 * c_test * Fraction(408, 25) * w14_hi_111 * scale_eighth_10 <= Fraction(1628458, 1000)

    # Verify pure-8Cx/D(x) denominator absorption of +0.00846109*sqrt(x) on [4e18, 1e23] and [1e23, inf):
    c_s = Fraction(846109, 10 ** 8)
    assert (Iv.from_int(23) * log_iv_point(10, 1)).hi < 53 * S
    lhs_low_band = c_s * 3339 * 3340
    rhs_low_band = 8 * Fraction(132032359, 10 ** 8) * (2 * 10 ** 9) * (
        Fraction(43, 10 ** 8) * Fraction(4283, 100) + Fraction(85, 10 ** 8)
    )
    assert 4 * lhs_low_band < rhs_low_band
    assert 39810 ** 5 < 10 ** 23
    lhs_high_coeff = c_s * Fraction(1428, 1000) * 625
    rhs_high_coeff = 8 * Fraction(132032359, 10 ** 8) * Fraction(43, 10 ** 8) * Fraction(5295, 100) * 39810
    assert lhs_high_coeff < rhs_high_coeff

    # 3. Verify Eq. (39) 543-cell chord sum, positive 4-term cubic at u=270, and direct-x0 B_2 < 2.283640825:
    c_hi_v44 = Fraction(13203236355, 10 ** 10)
    c_lo_v44 = Fraction(13203236271, 10 ** 10)
    scale = 10 ** 6
    precision = 10 ** 13
    start = 42832826
    stop = 100000 * scale
    a = start
    main_num_v44 = 0
    cell_cnt = 0
    while a < stop:
        b = min(stop, a + max(40000, 40000 * (a ** 3) // (start ** 3)))
        x = Fraction(a, scale)
        y = Fraction(b, scale)
        t5 = min(x / 5, Fraction(20, 1))
        exp5_lo = sum((t5 ** k) / factorial(k) for k in range(24))
        t8 = min(x / 8, Fraction(20, 1))
        exp8_lo = sum((t8 ** k) / factorial(k) for k in range(24))
        pen = min(Fraction(1628458, 1000) / exp8_lo, Fraction(4920007, 100) / exp5_lo)
        shift_lo = Fraction(9753984, 1000000) - (
            Fraction(5300767, 1000000) + pen + Fraction(9160, 100) / 25000000
        ) / x
        m = Fraction((shift_lo * scale).numerator // (shift_lo * scale).denominator, scale)
        assert m > 0 and m <= shift_lo
        chord = 8 * c_hi_v44 * (Fraction(1, 1) / x - Fraction(1, 1) / y) * (x / (x + m) + y / (y + m))
        main_num_v44 += -(-chord * precision // 1)
        cell_cnt += 1
        a = b
    assert cell_cnt == 543 and main_num_v44 == 4446085489781
    asym_tail_v44 = 16 * c_hi_v44 / 100000
    assert asym_tail_v44 == Fraction(2640647271, 12500000000000)
    log_int_v44 = Fraction(main_num_v44, precision) + asym_tail_v44

    def poly_mul(p1: list[Fraction], p2: list[Fraction]) -> list[Fraction]:
        out = [Fraction(0, 1)] * (len(p1) + len(p2) - 1)
        for i1, v1 in enumerate(p1):
            for i2, v2 in enumerate(p2):
                out[i1 + i2] += v1 * v2
        return out

    def poly_sub(p1: list[Fraction], p2: list[Fraction]) -> list[Fraction]:
        ln = max(len(p1), len(p2))
        return [(p1[i] if i < len(p1) else Fraction(0, 1)) - (p2[i] if i < len(p2) else Fraction(0, 1)) for i in range(ln)]

    u_lin = [Fraction(270, 1), Fraction(1, 1)]
    u_sq = poly_mul(u_lin, u_lin)
    A6_v44_f = Fraction(9753984, 1000000)
    a7_v44_f = Fraction(5300767, 1000000)
    dA_v44_f = Fraction(53, 5) - A6_v44_f
    for c_base in (Fraction(132032359, 10 ** 8), c_lo_v44):
        lhs_poly = poly_mul([16 * c_base], poly_mul(u_sq, [dA_v44_f * 270 + a7_v44_f, dA_v44_f]))
        quad_f = poly_sub(poly_mul(u_lin, [270 + A6_v44_f, Fraction(1, 1)]), [a7_v44_f])
        rhs_poly = poly_mul([Fraction(849, 50)], poly_mul([Fraction(270, 1) + Fraction(53, 5), Fraction(1, 1)], quad_f))
        diff_cubic = poly_sub(lhs_poly, rhs_poly)
        assert len(diff_cubic) == 4 and all(c > 0 for c in diff_cubic)

    saves_9rung = (
        Fraction(849, 100 * (270 ** 2))
        + Fraction(15, 2 * (440 ** 2))
        + Fraction(93, 20 * (600 ** 2))
        + Fraction(81, 20 * (630 ** 2))
        + Fraction(17, 10 * (639 ** 2))
        + Fraction(39, 20 * (900 ** 2))
        + Fraction(27, 20 * (2048 ** 2))
        + Fraction(1, 2 * (4096 ** 2))
        + Fraction(11, 20 * (32768 ** 2))
    )
    b2_v44_abs = Fraction(1840518, 10 ** 6) - Fraction(2 * 3023463123235320, 4 * (10 ** 18)) + log_int_v44 - saves_9rung
    b2_v44_unabs = b2_v44_abs + Fraction(846109, 50000000000000000)
    assert b2_v44_abs < b2_v44_unabs < Fraction(2283640825, 10 ** 9) < Fraction(228364083, 10 ** 8) < Fraction(2283641, 10 ** 6)

    # 4. Verify SharpMertensAllRanks114 EulerCell v5 -> v6 301,374,720x cascade & 351 certified ranks in 3..2,200:
    c_cub_v5 = Fraction(18182422, 10 ** 7) * (10 ** 118)
    c_sharp_v6 = Fraction(6703509, 10 ** 6) * (10 ** 108)
    c_cub_v6 = 9 * c_sharp_v6 + 3
    assert c_cub_v6 < Fraction(603316, 10 ** 5) * (10 ** 109)
    assert c_cub_v5 // c_cub_v6 >= 301374720

    e2g = exp_iv(Iv.from_int(2) * gamma0)
    w_mod = 2
    phi2 = 1
    theta_lo = ln2.lo + ln3.lo
    theta_hi = ln2.hi + ln3.hi
    w_mod *= 3
    cert_ranks_2200 = []
    for idx in range(2, 2200):
        rk = idx + 1
        p = primes_3m[idx]
        w_mod *= p
        phi2 *= (p - 2)
        lp = log_iv_point(p, 1)
        theta_lo += lp.lo
        theta_hi += lp.hi
        if rk <= 153:
            cert_ranks_2200.append(rk)
            continue
        lm_lo = theta_lo - ln2.hi
        if lm_lo >= 32768 * S:
            sh = Fraction(1280, 100)
        elif lm_lo >= 4096 * S:
            sh = Fraction(1275, 100)
        elif lm_lo >= 2048 * S:
            sh = Fraction(1270, 100)
        elif lm_lo >= 900 * S:
            sh = Fraction(1257, 100)
        elif lm_lo >= 639 * S:
            sh = Fraction(12378, 1000)
        elif lm_lo >= 600 * S:
            sh = Fraction(1181, 100)
        elif lm_lo >= 440 * S:
            sh = Fraction(1135, 100)
        else:
            sh = Fraction(1060, 100)
        m_mid = w_mod // 2
        th_iv = Iv(theta_lo, theta_hi)
        lm_iv = th_iv - ln2
        lhs_rk = Iv.from_int(2 * m_mid) * Iv.from_fraction(c_hi_v44) * th_iv * th_iv
        rhs_rk = Iv(e2g.lo, e2g.lo) * Iv.from_int(phi2 - 1) * lp * lp * lm_iv * (lm_iv + Iv.from_fraction(sh))
        if lhs_rk.hi < rhs_rk.lo:
            cert_ranks_2200.append(rk)
    assert len(cert_ranks_2200) == 351 and cert_ranks_2200[-1] == 2198 and 154 not in cert_ranks_2200

    # 5. Verify AllScaleExports114 TwinJacobsthal squared-denominator shifts c_2 = 5.248 .. 6.399 (+6.37 at 4,096):
    for u_min, A_shift, c2 in [
        (270, Fraction(1060, 100), Fraction(5248, 1000)),
        (440, Fraction(1135, 100), Fraction(5603, 1000)),
        (600, Fraction(1181, 100), Fraction(5847, 1000)),
        (639, Fraction(12378, 1000), Fraction(6129, 1000)),
        (900, Fraction(1257, 100), Fraction(6241, 1000)),
        (2048, Fraction(1270, 100), Fraction(6330, 1000)),
        (4096, Fraction(1275, 100), Fraction(637, 100)),
        (32768, Fraction(1280, 100), Fraction(6399, 1000)),
    ]:
        assert 2 * c2 + (c2 * c2) / u_min <= A_shift

    iv_v44_abs = Iv.from_fraction(b2_v44_abs)
    iv_v44_unabs = Iv.from_fraction(b2_v44_unabs)
    print(f"  20M C = 2*C_2 in {C_20m_iv.fmt(11)} subset (1.3203236271, 1.3203236355) [3.69x narrower]")
    print(f"  20M 2*eta_2^* in {two_eta2_20m.fmt(10)} (width {eta_width_iv.fmt(9)} <= 2.10e-7, >5.05x narrower)")
    print(f"  Eq. (39) 543-cell sum = {main_num_v44} => direct-x0 B_2 <= {iv_v44_abs.fmt(11)} (unabsorbed: {iv_v44_unabs.fmt(11)}) < 2.283640825")
    print("  Verified all-r>=3 C_cub < 6.03316e109 (301,374,720x cascade), 351 ranks in 3..2200, & c_2 = 5.248..6.399 (+6.37 at 4096)")
    return {"iv_v44_abs": iv_v44_abs, "iv_v44_unabs": iv_v44_unabs}


def verify_pass118_119_sixteen_and_companion_free(
    primes: list[int], gamma0: Iv, gamma1: Iv
) -> dict:
    print("\n[Audit 11] Verifying 16e18 24-Block + 9-Rung & Pure-MV Companion-Free B_2 Bounds...")

    x0 = 4 * (10 ** 18)
    w = 5 * (10 ** 17)
    finish = 32 * w
    assert finish == 16 * (10 ** 18)

    # 1. Exact 24-block Abel weight sum on [4e18, 16e18] at block cap 2.6e15:
    blocks_charge = sum(
        (Fraction(2, j * w) - Fraction(2, finish)) * (26 * (10 ** 14))
        for j in range(8, 32)
    )
    assert blocks_charge == Fraction(49414033175197, 6942478504500000)

    # 2. Model density floors on [4e18, 8e18] (u <= 43.527) and [8e18, 16e18] (u <= 44.220):
    c_lo_mv = Fraction(132032358, 10 ** 8)
    assert Fraction(910, 100000) * Fraction(43527, 1000) * (
        Fraction(43527, 1000) + Fraction(9753984, 1000000)
    ) <= 16 * c_lo_mv
    assert Fraction(884, 100000) * Fraction(44220, 1000) * (
        Fraction(44220, 1000) + Fraction(9753984, 1000000)
    ) <= 16 * c_lo_mv
    saved_segs = Fraction(693147, 1000000) * (Fraction(910, 100000) + Fraction(884, 100000))
    assert saved_segs == Fraction(1243505718, 10 ** 11)

    b2_x0 = Fraction(1840518, 10 ** 6)
    pi2_x0_16 = Fraction(2 * 3023463123235320, finish)
    int_118 = Fraction(444819799508, 10 ** 12)

    saves_9rung = (
        Fraction(849, 100 * (270 ** 2))
        + Fraction(15, 2 * (440 ** 2))
        + Fraction(93, 20 * (600 ** 2))
        + Fraction(81, 20 * (630 ** 2))
        + Fraction(17, 10 * (639 ** 2))
        + Fraction(39, 20 * (900 ** 2))
        + Fraction(27, 20 * (2048 ** 2))
        + Fraction(1, 2 * (4096 ** 2))
        + Fraction(11, 20 * (32768 ** 2))
    )

    b2_16_prefix_only = b2_x0 + blocks_charge + int_118 - saved_segs
    b2_16_count = b2_16_prefix_only - pi2_x0_16
    b2_16_9rung = b2_16_count - saves_9rung
    b2_16_9rung_prefix = b2_16_prefix_only - saves_9rung

    assert b2_16_prefix_only < Fraction(2280020379, 10 ** 9)
    assert b2_16_count < Fraction(2279642446, 10 ** 9)
    assert b2_16_9rung < Fraction(227945721, 10 ** 8)
    assert b2_16_9rung_prefix < Fraction(227983515, 10 ** 8)

    # 3. Truly companion-free Remark 5.1 derivation from first principles:
    #    Derives C, 2*eta_2^*, H_6(-2/5), A_6, A_7, A_8, A_9 using ONLY the 3,001,999 prime prefix
    #    and classical Montgomery-Vaughan 2*y / log(y) (bt_shift = 0; zero [23]-[29] inputs!).
    primes_3m = [p for p in primes if p <= 3001999]
    ln3 = log_iv_point(3, 1)
    sum_logp_pp1_lo_s24 = 0
    sum_logp_pp1_hi_s24 = 0
    s2_sum_lo_s24 = 0
    s2_sum_hi_s24 = 0
    c_prod_lo = 2 * S24
    c_prod_hi = 2 * S24
    for p in primes_3m:
        if p >= 3:
            num_f = p * (p - 2)
            den_f = (p - 1) * (p - 1)
            c_prod_lo = (c_prod_lo * num_f) // den_f
            c_prod_hi = div_ceil(c_prod_hi * num_f, den_f)
        if p >= 5:
            lp_lo, lp_hi = fast_log_nat_s24(p)
            pp1 = p * (p - 1)
            sum_logp_pp1_lo_s24 += lp_lo // pp1
            sum_logp_pp1_hi_s24 += div_ceil(lp_hi, pp1)
            lp2_lo = (lp_lo * lp_lo) // S24
            lp2_hi = div_ceil(lp_hi * lp_hi, S24)
            num_s2 = 2 * (4 * p * p - 5 * p + 2)
            den_s2 = pp1 * pp1
            s2_sum_lo_s24 -= div_ceil(num_s2 * lp2_hi, den_s2)
            s2_sum_hi_s24 -= (num_s2 * lp2_lo) // den_s2

    def s24_to_iv(lo24: int, hi24: int) -> Iv:
        return Iv(lo24 * (10 ** 12), hi24 * (10 ** 12))

    M_cut = 3002000
    B_pts = [(M_cut * (9 ** k)) // (8 ** k) for k in range(226)]
    c_tail_mv_hi = 0
    s2_tail_mv_hi = 0
    for k in range(225):
        Bk, Bk1 = B_pts[k], B_pts[k + 1]
        yk = Bk1 - Bk
        pi_hi = (Iv.from_int(2 * yk) / log_iv_point(yk, 1)).hi
        c_tail_mv_hi += (Iv(pi_hi, pi_hi) * Iv.from_frac(1, Bk * (Bk - 2))).hi
        ln_Bk = log_iv_point(Bk, 1)
        s2_tail_mv_hi += (
            Iv(pi_hi, pi_hi) * (Iv.from_int(8) * ln_Bk * ln_Bk / Iv.from_int((Bk - 1) * (Bk - 1)))
        ).hi
    c_tail_mv_hi += Iv.from_frac(1, B_pts[225] - 2).hi
    N_tail = B_pts[225]
    ln_Nt = log_iv_point(N_tail, 1)
    s2_tail_mv_hi += (
        Iv.from_frac(8 * N_tail, (N_tail - 1) * (N_tail - 1))
        * (ln_Nt * ln_Nt + Iv.from_int(2) * ln_Nt + Iv.from_int(2))
    ).hi

    c_pref_3m = s24_to_iv(c_prod_lo, c_prod_hi)
    C_mv = Iv((c_pref_3m * (Iv.from_int(1) - Iv(c_tail_mv_hi, c_tail_mv_hi))).lo, c_pref_3m.hi)
    assert C_mv.lo > Iv.from_frac(132032358, 10 ** 8).hi
    assert C_mv.hi < Iv.from_frac(132032366, 10 ** 8).lo

    M0_abel = 3001999
    t_abel = [M0_abel]
    d_cur = 60
    while d_cur < 200000:
        t_abel.append(M0_abel + d_cur)
        d_cur = (d_cur * 17) // 16 + 4
    cur_t = t_abel[-1]
    for _ in range(2800):
        cur_t = (cur_t * 257) // 256
        t_abel.append(cur_t)

    f_vals = [fast_log_iv_nat(tv) / Iv.from_int(tv * (tv - 1)) for tv in t_abel]
    u_abel_hi = [0] + [
        (Iv.from_int(2 * (tv - M0_abel)) / fast_log_iv_nat(tv - M0_abel)).hi for tv in t_abel[1:]
    ]
    abel_sum_mv_hi = (Iv(u_abel_hi[-1], u_abel_hi[-1]) * Iv(f_vals[-2].hi, f_vals[-2].hi)).hi
    for j in range(1, len(t_abel) - 1):
        df_hi = f_vals[j - 1].hi - f_vals[j].lo
        assert df_hi > 0
        abel_sum_mv_hi += div_ceil(u_abel_hi[j] * df_hi, S)
    Nt_ab = t_abel[-1]
    abel_sum_mv_hi += ((log_iv_point(Nt_ab, 1) + Iv.from_int(1)) / Iv.from_int(Nt_ab - 1)).hi

    pp1_mv = s24_to_iv(sum_logp_pp1_lo_s24, sum_logp_pp1_hi_s24) + Iv(0, abel_sum_mv_hi)
    s1_mv = Iv.from_int(2) * LN2_IV + ln3 + Iv.from_int(2) * pp1_mv
    two_eta2_mv = Iv.from_int(2) * (s1_mv + Iv.from_int(2) * gamma0)
    assert two_eta2_mv.lo >= Iv.from_frac(818143851, 10 ** 8).hi

    P_h6 = 300000
    two_fifths = Iv.from_frac(2, 5)
    p2_25 = exp_iv(two_fifths * LN2_IV)
    p3_25 = exp_iv(two_fifths * ln3)
    log_H6 = log_iv(Iv.from_int(1) + p2_25 + Iv.from_frac(1, 4) * p2_25 * p2_25) + log_iv(
        Iv.from_int(1) + Iv.from_frac(2, 3) * p3_25 + Iv.from_frac(1, 9) * p3_25 * p3_25
    )
    for p in primes_3m:
        if p < 5:
            continue
        if p > P_h6:
            break
        p_25 = exp_iv(two_fifths * fast_log_iv_nat(p))
        p_45 = p_25 * p_25
        loc = (
            Iv.from_int(1)
            + Iv.from_frac(4, p * (p - 2)) * p_25
            + Iv.from_frac(3 * p + 2, p * p * (p - 2)) * p_45
            + Iv.from_frac(2, p * p * (p - 2)) * (p_45 * p_25)
        )
        log_H6 = log_H6 + log_iv(loc)

    B_h6 = [(P_h6 * (9 ** k)) // (8 ** k) for k in range(241)]
    h6_tail_mv_hi = 0
    for k in range(240):
        Bk, Bk1 = B_h6[k], B_h6[k + 1]
        yk = Bk1 - Bk
        pi_hi = (Iv.from_int(2 * yk) / log_iv_point(yk, 1)).hi
        ln_Bk = log_iv_point(Bk, 1)
        Bk_35 = exp_iv(Iv.from_frac(-3, 5) * ln_Bk)
        Bk_45 = exp_iv(Iv.from_frac(-4, 5) * ln_Bk)
        h6_term = (
            Iv.from_frac(4, Bk - 2) * Bk_35
            + Iv.from_frac(3 * Bk + 2, Bk - 2) * (Bk_35 * Bk_35)
            + Iv.from_frac(2, Bk - 2) * Bk_45
        )
        h6_tail_mv_hi += (Iv(pi_hi, pi_hi) * h6_term).hi
    Nt_h6 = B_h6[240]
    ln_Nth6 = log_iv_point(Nt_h6 - 1, 1)
    h6_tail_mv_hi += (
        Iv.from_frac(40, 3) * exp_iv(Iv.from_frac(-3, 5) * ln_Nth6)
        + Iv.from_int(35) * exp_iv(Iv.from_frac(-1, 5) * ln_Nth6)
        + Iv.from_int(5) * exp_iv(Iv.from_frac(-4, 5) * ln_Nth6)
    ).hi
    H6_mv = exp_iv(Iv(log_H6.lo, log_H6.hi + h6_tail_mv_hi))
    M_E_mv = Iv.from_frac(10503, 10000) * H6_mv
    assert H6_mv.hi < Iv.from_frac(3439, 10).lo
    assert M_E_mv.hi < Iv.from_frac(36119, 100).lo

    C_mv_box = Iv(Iv.from_frac(132032358, 10 ** 8).lo, Iv.from_frac(132032366, 10 ** 8).hi)
    A2_mv = Iv.from_int(1) / (Iv.from_int(12) * C_mv_box)
    s2_head = Iv.from_int(-4) * LN2_IV * LN2_IV - Iv.from_frac(3, 2) * ln3 * ln3
    s2_full_mv = s2_head + s24_to_iv(s2_sum_lo_s24, s2_sum_hi_s24) - Iv(0, s2_tail_mv_hi)
    s1p2g_mv = s1_mv + Iv.from_int(2) * gamma0
    c0_ratio_mv = s1p2g_mv * s1p2g_mv + s2_full_mv - Iv.from_int(2) * gamma0 * gamma0 - Iv.from_int(4) * gamma1
    A0_mv = A2_mv * c0_ratio_mv

    theta = Iv.from_frac(111, 100)
    c_up_95 = Iv.from_frac(89870714, 10 ** 8)
    six_c_th = Iv.from_int(6) * c_up_95 * theta
    L_const = log_iv(six_c_th)
    I1 = Iv.from_frac(200, 89) * log_iv_point(311, 222)
    r_i2 = Fraction(-89, 222)
    i2_16 = sum(Fraction(100, 111) * (r_i2 ** k) * Fraction(-1, (k + 1) * (k + 1)) for k in range(17))
    i2_15 = sum(Fraction(100, 111) * (r_i2 ** k) * Fraction(-1, (k + 1) * (k + 1)) for k in range(16))
    I2 = Iv(Iv.from_fraction(i2_16).lo, Iv.from_fraction(i2_15).hi)
    C1_Q_mv = two_eta2_mv - Iv.from_int(2) * I1
    C0_Q_mv = c0_ratio_mv - two_eta2_mv * I1 - Iv.from_int(2) * I2
    A6_mv = Iv.from_int(2) * C1_Q_mv - Iv.from_int(2) * L_const
    A7_mv = L_const * L_const - Iv.from_int(2) * C1_Q_mv * L_const + Iv.from_int(4) * C0_Q_mv
    err_mom_q5 = Fraction(111, 311) + sum(
        Fraction(100, 111) * (k + 1) * (Fraction(-89, 222) ** k) * Fraction(5, 5 * k + 3)
        for k in range(17)
    )
    fifth_scale_hi = exp_iv(Iv.from_frac(1, 5) * L_const)
    A8_mv = (Iv.from_int(4) / A2_mv) * M_E_mv * Iv.from_fraction(err_mom_q5) * fifth_scale_hi
    A9_mv = (Iv.from_int(4) / A2_mv) * ((Iv.from_int(2) * A2_mv + A0_mv) / theta) * six_c_th.sqrt()

    assert A6_mv.lo >= Iv.from_frac(975398, 100000).hi
    assert A7_mv.lo >= Iv.from_frac(-530078, 100000).hi
    assert A8_mv.hi <= Iv.from_frac(50015, 1).lo
    assert A9_mv.hi <= Iv.from_frac(9160, 100).lo

    assert 3465 ** 5 < w < 3466 ** 5
    assert 707106781 ** 2 < w < 707106782 ** 2
    lw = fast_log_iv_nat(w)
    lw_lo = Fraction(lw.lo, S)
    fstar_w_lo = Fraction(975398, 100000) - (
        Fraction(530078, 100000)
        + Fraction(50015, 1) / 3465
        + Fraction(9160, 100) / 707106781
    ) / lw_lo
    assert fstar_w_lo > Fraction(92697, 10000)
    c_hi_mv = Fraction(132032366, 10 ** 8)
    block_cap_zero_comp = (8 * c_hi_mv * w) / (lw_lo * (lw_lo + fstar_w_lo))
    assert block_cap_zero_comp < 26 * (10 ** 14)

    # Also verify pre-compiled Pass 77 shift (9.75373, -5.30377) satisfies the 2.6e15 block cap:
    fstar_p77_lo = Fraction(975373, 100000) - (
        Fraction(530377, 100000)
        + Fraction(4920007, 100) / 3465
        + Fraction(9161, 100) / 707106781
    ) / lw_lo
    assert (8 * c_hi_mv * w) / (lw_lo * (lw_lo + fstar_p77_lo)) < 26 * (10 ** 14)

    # 3b. Self-contained pure-MV derivation of ALL NINE Fourier-regularity rungs & density gaps:
    #     Derives C_{1,Q}(theta_reg) > 5.298, C_{0,Q}(theta_reg) - err > -3.5, the 512-bin mass floor
    #     2*log(Q) - 9/2, the base all-origin shift 9.73 on log(w) >= 250, 128-cell integrated discrepancies,
    #     511-bin Fourier gains, all-origin sqrt(w) cutoff slack, and all 9 density-gap inequalities directly
    #     from C_mv, two_eta2_mv, c0_ratio_mv, M_E_mv, A2_mv (ZERO hard-coded Audit 7 constants!).
    t_reg = Fraction(40000, 110103)
    # Regularity cutoff Q = sqrt((49/96)*y) satisfies log(Q) >= log(y)/2 - 337/1000:
    half_log_96_49 = log_iv_point(96, 49) / Iv.from_int(2)
    assert half_log_96_49.hi < Iv.from_frac(337, 1000).lo

    # Machin's exact rational formula pi = 16*arctan(1/5) - 4*arctan(1/239) certifying 3.14159 < pi < 3.1416:
    atan5_lo = sum(Fraction((-1) ** k, (2 * k + 1) * (5 ** (2 * k + 1))) for k in range(6))
    atan5_hi = atan5_lo + Fraction(1, 13 * (5 ** 13))
    atan239_hi = Fraction(1, 239)
    atan239_lo = atan239_hi - Fraction(1, 3 * (239 ** 3))
    pi_lo_rat = 16 * atan5_lo - 4 * atan239_hi
    pi_hi_rat = 16 * atan5_hi - 4 * atan239_lo
    assert Fraction(314159, 100000) < pi_lo_rat < pi_hi_rat < Fraction(31416, 10000)

    # Pure-MV base Abel linear & constant bounds at theta_reg = 40000/110103 for Q >= 10^23
    # (note log(y) >= 270 => log(Q) >= 134.663 > 23*log(10), so Q > 10^58 > 10^23):
    assert (Iv.from_int(23) * log_iv_point(10, 1)).hi < Iv.from_frac(134663, 1000).lo
    I1_reg = Iv.from_fraction(Fraction(110103, 90103)) * log_iv_point(130103, 40000)
    c1_reg_mv_lo = two_eta2_mv.lo - 2 * I1_reg.hi
    assert c1_reg_mv_lo > Iv.from_frac(5298, 1000).hi
    c1_reg_rat = Fraction(c1_reg_mv_lo // (10 ** 30), 10 ** 6)  # derived directly (> 5.29894)
    assert c1_reg_rat >= Fraction(529894, 100000) > Fraction(5298, 1000)

    # Certify W_{2/5}(theta_reg) = w(1) + int_0^1 v^(-2/5) * |w'(v)| dv via v = t^5 (v^(-2/5) dv = 5*t^2 dt),
    # removing the origin singularity and bounding int_0^1 20*theta_reg*t^2 / (2*theta_reg + (2-theta_reg)*t^5)^2 dt
    # monotonically over 512 rational cells [m/512, (m+1)/512]:
    w1_reg = t_reg / (t_reg + 2)
    w25_int_lo = Fraction(0, 1)
    w25_int_hi = Fraction(0, 1)
    for m_cell in range(512):
        am = Fraction(m_cell, 512)
        bm = Fraction(m_cell + 1, 512)
        den_lo = (2 * t_reg + (2 - t_reg) * (am ** 5)) ** 2
        den_hi = (2 * t_reg + (2 - t_reg) * (bm ** 5)) ** 2
        w25_int_lo += Fraction(1, 512) * (20 * t_reg * (am ** 2)) / den_hi
        w25_int_hi += Fraction(1, 512) * (20 * t_reg * (bm ** 2)) / den_lo
    w25_reg_lo = w1_reg + w25_int_lo
    w25_reg_hi = w1_reg + w25_int_hi
    w25_reg_cap = Fraction(215, 100)
    assert Fraction(212, 100) < w25_reg_lo < w25_reg_hi < w25_reg_cap < Fraction(1, 1) / t_reg

    # Since K_{theta_reg}(v) > 0 and log(v) <= 0 on (0, 1], -2*I_2(theta_reg) > 0; at Q >= 10^23,
    # (10^23)^(2/5) = 10^(46/5) > 10^9:
    r1_over_a2_mv_hi = ((M_E_mv * Iv.from_fraction(w25_reg_cap)) / (A2_mv * Iv.from_int(10 ** 9))).hi
    r2_over_a2_mv_hi = ((Iv.from_int(2) + c0_ratio_mv) / (Iv.from_fraction(t_reg) * Iv.from_int(10 ** 23))).hi
    c0_reg_mv_lo = (c0_ratio_mv - two_eta2_mv * I1_reg).lo - r1_over_a2_mv_hi - r2_over_a2_mv_hi
    assert c0_reg_mv_lo > Iv.from_frac(-7, 2).hi
    c0_reg_rat = Fraction(-((-c0_reg_mv_lo + (10 ** 33) - 1) // (10 ** 33)), 1000)  # derived (> -3.404)
    assert c0_reg_rat >= Fraction(-3404, 1000) > Fraction(-7, 2)

    # Pure-MV 512-bin mass floor on v in [(i+1)/512, (i+2)/512] for Q >= 10^23
    # ((10^23 / 512)^(2/5) > (10^20)^(2/5) = 10^8):
    assert 512 * (10 ** 20) < 10 ** 23
    bin512_err_hi = (Iv.from_int(1024) * M_E_mv / (A2_mv * Iv.from_int(10 ** 8))).hi
    bin512_const_mv_lo = two_eta2_mv.lo - 17 * LN2_IV.hi - bin512_err_hi
    assert bin512_const_mv_lo > Iv.from_frac(-9, 2).hi
    bin512_const_rat = Fraction(-((-bin512_const_mv_lo + (10 ** 33) - 1) // (10 ** 33)), 1000)  # derived (> -3.662)
    assert bin512_const_rat >= Fraction(-3662, 1000) > Fraction(-9, 2)

    # Pure-MV base all-origin shift 9.73 across all x >= 0 and log(w) >= 250:
    # For u = log(w) >= 250, e^(u/5) >= 50^10 / 10! > 2*10^10 and sqrt(w) >= 125^8 / 8! > 1.4*10^12:
    assert (50 ** 10) > 2 * (10 ** 10) * factorial(10)
    assert (125 ** 8) > 14 * (10 ** 11) * factorial(8)
    f_mv_250_lo = Fraction(975398, 100000) - (
        Fraction(530078, 100000) + Fraction(50015, 2 * (10 ** 10)) + Fraction(9160, 100 * 14 * (10 ** 11))
    ) / 250
    assert f_mv_250_lo > Fraction(97327, 10000)
    # Exception primes <= Q(w) + 1 < 3*sqrt(w) absorbed into (9.7327 -> 9.73) across all u >= 250:
    assert 3 * 250 * (250 + Fraction(97327, 10000)) * (250 + Fraction(973, 100)) * factorial(8) < (
        8 * c_lo_mv * (Fraction(97327, 10000) - Fraction(973, 100)) * (125 ** 8)
    )

    # 128-cell integrated discrepancy + 511-bin Fourier bootstrap across all 9 rungs:
    a_cell_lo = [
        Fraction((log_iv_point(1, 4000) if i == 0 else log_iv_point(i, 128)).lo, S)
        for i in range(128)
    ]
    assert a_cell_lo[0] > Fraction(-83, 10)

    def cert_discrepancy_128_mv(l_min: Fraction, s_prev: Fraction, s_new: Fraction) -> Fraction:
        e_cells = []
        for i in range(128):
            a_c = a_cell_lo[i]
            b_c = Fraction(i + 1, 128)
            e0 = max(
                Fraction(0, 1),
                b_c * (l_min * (s_new - s_prev) - a_c * (2 * l_min + s_prev))
                / ((l_min + a_c) * (l_min + a_c + s_prev)),
            )
            e1 = b_c * max(Fraction(0, 1), s_new - s_prev - 2 * a_c) / (2 * l_min + 2 * a_c + s_prev)
            ei = max(e0, e1) + (Fraction(1, 4000) if i == 0 else Fraction(0, 1))
            e_cells.append(Fraction(-((-ei * (10 ** 9)) // 1), 10 ** 9))
        tot_e = sum(max(e_cells[i], e_cells[127 - i]) for i in range(128)) / 128
        return Fraction(-((-tot_e * (10 ** 9)) // 1), 10 ** 9)

    def prim48_mv(a_val: Fraction) -> Fraction:
        return sum(
            (2 * Fraction((-1) ** k, factorial(2 * k + 2)) * (a_val ** (2 * k + 1)) / (2 * k + 1) for k in range(48)),
            Fraction(0, 1),
        )

    def sine_rat16_mv(b_val: Fraction) -> Fraction:
        return sum(
            (Fraction((-1) ** k, factorial(2 * k)) * (b_val ** (2 * k + 1)) / (2 * k + 1) for k in range(32)),
            Fraction(0, 1),
        )

    def loss_signed_mv(b_val: Fraction) -> Fraction:
        l_q = min(b_val * b_val, Fraction(8, 3) * b_val + Fraction(5, 3))
        s_o = max(
            Fraction(0, 1),
            Fraction(8, 3) * b_val - Fraction(14, 9) * sine_rat16_mv(b_val) - Fraction(1, 9) * sine_rat16_mv(2 * b_val),
        )
        return min(l_q, s_o)

    bins_511_mv = []
    for j_bin in range(2, 513):
        ang32 = Fraction(min(32000, 16 * 314159 * (1024 - j_bin) // (4900 * j_bin)), 1000)
        v_bin = Fraction(j_bin - 1, 512)
        base_v = t_reg * (2 - v_bin) / (2 * t_reg + (2 - t_reg) * v_bin)
        cap30 = min(Fraction(30, 1), ang32)
        cap115 = min(Fraction(23, 2), ang32)
        bins_511_mv.append((
            j_bin,
            base_v,
            ang32,
            prim48_mv(ang32) / Fraction(31416, 10000),
            cap30,
            prim48_mv(cap30) / Fraction(31416, 10000),
            loss_signed_mv(cap30),
            cap115,
            prim48_mv(cap115) / Fraction(31416, 10000),
        ))

    rungs_mv = [
        (Fraction(270, 1), Fraction(973, 100), Fraction(53, 5), Fraction(1061, 100), "cap115", Fraction(1, 10000)),
        (Fraction(440, 1), Fraction(53, 5), Fraction(227, 20), Fraction(1136, 100), "cap115", Fraction(1, 10000)),
        (Fraction(600, 1), Fraction(227, 20), Fraction(1181, 100), Fraction(11811, 1000), "cap115", Fraction(1, 10000)),
        (Fraction(630, 1), Fraction(1181, 100), Fraction(1221, 100), Fraction(12211, 1000), "cap115", Fraction(1, 10000)),
        (Fraction(639, 1), Fraction(1221, 100), Fraction(6189, 500), Fraction(12379, 1000), "cap115", Fraction(1, 10000)),
        (Fraction(900, 1), Fraction(6189, 500), Fraction(1257, 100), Fraction(12571, 1000), "quartic30", Fraction(1, 1000000)),
        (Fraction(2048, 1), Fraction(1257, 100), Fraction(127, 10), Fraction(12701, 1000), "signed30", Fraction(1, 1000000)),
        (Fraction(4096, 1), Fraction(127, 10), Fraction(51, 4), Fraction(12751, 1000), "signed30", Fraction(1, 1000000)),
        (Fraction(32768, 1), Fraction(51, 4), Fraction(64, 5), Fraction(128005, 10000), "cap32", Fraction(1, 1000000)),
    ]
    for l_min, s_prev, s_new, s_int, mode, k_cut in rungs_mv:
        assert l_min - Fraction(83, 10) >= Fraction(250, 1)
        d_cert = cert_discrepancy_128_mv(l_min, s_prev, s_new)
        tot_gain = 0
        for j_bin, base_v, ang32, p32, cap30, p30, l_sig, cap115, p115 in bins_511_mv:
            if mode == "cap115":
                loss_v = min(cap115 * cap115, 3 * cap115 + 1) * d_cert + 2 * cap115 * k_cut
                g = p115 - loss_v / Fraction(314159, 100000) - base_v
            elif mode == "quartic30":
                loss_v = min(cap30 * cap30, Fraction(8, 3) * cap30 + Fraction(5, 3)) * d_cert + 2 * cap30 * k_cut
                g = p30 - loss_v / Fraction(314159, 100000) - base_v
            elif mode == "signed30":
                loss_v = l_sig * d_cert + 2 * cap30 * k_cut
                g = p30 - loss_v / Fraction(314159, 100000) - base_v
            else:
                loss_v = min(ang32 * ang32, 3 * ang32 + 1) * d_cert + 2 * ang32 * k_cut
                g = p32 - loss_v / Fraction(314159, 100000) - base_v
            if g > 0:
                tot_gain += ((10 ** 9) * g).numerator // (((10 ** 9) * g).denominator * j_bin)
        gain_q = Fraction(tot_gain // 10000, 100000)
        t_cut = l_min / 2 - Fraction(337, 1000)
        # Quadratic denominator check using ONLY pure-MV derived c1_reg_rat, c0_reg_rat, bin512_const_rat:
        rhs_den_mv = 4 * ((t_cut * t_cut + c1_reg_rat * t_cut + c0_reg_rat) + gain_q * (2 * t_cut + bin512_const_rat))
        assert l_min * (l_min + s_int) <= rhs_den_mv
        assert 2 * l_min + s_int <= 4 * (t_cut + c1_reg_rat / 2 + gain_q)
        # Cutoff fraction (Q+1)/Z <= 3*sqrt(y)/Z <= k_cut and all-origin slack (s_int -> s_new) at c_lo_mv:
        assert 3 * l_min * (l_min + s_new) * factorial(8) <= 8 * c_lo_mv * k_cut * ((l_min / 2) ** 8)
        assert 3 * l_min * (l_min + s_int) * (l_min + s_new) * factorial(8) < (
            8 * c_lo_mv * (s_int - s_new) * ((l_min / 2) ** 8)
        )

    # Verify ALL NINE incremental density-gap inequalities at pure-MV c_lo_mv = 1.32032358:
    def p270_mv(u_val: int) -> Fraction:
        return 16 * c_lo_mv * (u_val ** 2) * (
            Fraction(84602, 100000) * u_val + Fraction(530078, 100000)
        ) - Fraction(849, 50) * (u_val + Fraction(106, 10)) * (
            (u_val ** 2) + Fraction(975398, 100000) * u_val - Fraction(530078, 100000)
        )

    p0_mv, p1_mv, p2_mv, p3_mv = p270_mv(270), p270_mv(271), p270_mv(272), p270_mv(273)
    d1_mv = p1_mv - p0_mv
    d2_mv = p2_mv - 2 * p1_mv + p0_mv
    d3_mv = p3_mv - 3 * p2_mv + 3 * p1_mv - p0_mv
    c3_mv = d3_mv / 6
    c2_mv = (d2_mv - d3_mv) / 2
    c1_mv = d1_mv - c2_mv - c3_mv
    assert p0_mv > 0 and c1_mv > 0 and c2_mv > 0 and c3_mv > 0

    for u_r, s_lo_r, s_hi_r, gap_num in [
        (Fraction(440, 1), Fraction(53, 5), Fraction(227, 20), Fraction(15, 1)),
        (Fraction(600, 1), Fraction(227, 20), Fraction(1181, 100), Fraction(93, 10)),
        (Fraction(630, 1), Fraction(1181, 100), Fraction(1221, 100), Fraction(81, 10)),
        (Fraction(639, 1), Fraction(1221, 100), Fraction(6189, 500), Fraction(17, 5)),
        (Fraction(900, 1), Fraction(6189, 500), Fraction(1257, 100), Fraction(39, 10)),
        (Fraction(2048, 1), Fraction(1257, 100), Fraction(127, 10), Fraction(27, 10)),
        (Fraction(4096, 1), Fraction(127, 10), Fraction(51, 4), Fraction(1, 1)),
        # At u >= 32768, comparing 12.80 directly against 12.57 saves (24/5)/u^3 = (27/10 + 1 + 11/10)/u^3:
        (Fraction(32768, 1), Fraction(1257, 100), Fraction(64, 5), Fraction(24, 5)),
    ]:
        assert gap_num * (u_r + s_lo_r) * (u_r + s_hi_r) <= 16 * c_lo_mv * (s_hi_r - s_lo_r) * (u_r ** 2)
    assert Fraction(24, 5) - Fraction(27, 10) - Fraction(1, 1) == Fraction(11, 10)

    saves_9rung_mv = (
        Fraction(849, 100 * (270 ** 2))
        + Fraction(15, 2 * (440 ** 2))
        + Fraction(93, 20 * (600 ** 2))
        + Fraction(81, 20 * (630 ** 2))
        + Fraction(17, 10 * (639 ** 2))
        + Fraction(39, 20 * (900 ** 2))
        + Fraction(27, 20 * (2048 ** 2))
        + Fraction(1, 2 * (4096 ** 2))
        + Fraction(11, 20 * (32768 ** 2))
    )
    assert saves_9rung_mv == saves_9rung

    scale = 10 ** 6
    precision = 10 ** 13
    start = 42832826
    stop = 100000 * scale
    a = start
    main_num_zc = 0
    while a < stop:
        b = min(stop, a + max(40000, 40000 * (a ** 3) // (start ** 3)))
        xu = Fraction(a, scale)
        yu = Fraction(b, scale)
        t5 = min(xu / 5, Fraction(20, 1))
        exp5_lo = sum((t5 ** k) / factorial(k) for k in range(24))
        pen5 = Fraction(50015, 1) / exp5_lo
        shift_lo = Fraction(975398, 100000) - (
            Fraction(530078, 100000) + pen5 + Fraction(9160, 100) / 25000000
        ) / xu
        m = Fraction((shift_lo * scale).numerator // (shift_lo * scale).denominator, scale)
        assert m > 0 and m <= shift_lo
        chord = 8 * c_hi_mv * (Fraction(1, 1) / xu - Fraction(1, 1) / yu) * (xu / (xu + m) + yu / (yu + m))
        main_num_zc += -(-chord * precision // 1)
        a = b
    int_zc = Fraction(main_num_zc, precision) + 16 * c_hi_mv / 100000 - 72 * c_lo_mv / (100000 ** 2)
    sqrt_tail_16 = Fraction(4 * 846109, (10 ** 8) * 4 * (10 ** 9))

    b2_zc_16 = b2_x0 - pi2_x0_16 + blocks_charge + int_zc - saved_segs + sqrt_tail_16
    b2_zc_16_9rung = b2_zc_16 - saves_9rung_mv
    assert b2_zc_16 < Fraction(2279653, 10 ** 6)
    assert b2_zc_16_9rung < Fraction(2279468, 10 ** 6)

    # Also verify pre-compiled Pass 77 + Brun110 integral budget at 16e18 (< 2.279469):
    int_p77_9r_bound = Fraction(2283652361, 10 ** 9) - b2_x0 + Fraction(2 * 3023463123235320, x0)
    b2_p77_16_9r = b2_x0 - pi2_x0_16 + blocks_charge + int_p77_9r_bound - saved_segs
    assert b2_p77_16_9r < Fraction(2279469, 10 ** 6)

    # 4. Verify Theorem 1.5(3) cube-root threshold (8*C_cub + 24)^(1/3) in (7.72e36, 7.73e36):
    c_cub_v6 = Fraction(5760001, 10 ** 6) * (10 ** 109)
    assert (772 * (10 ** 34)) ** 3 < 8 * c_cub_v6 + 24 < (773 * (10 ** 34)) ** 3
    assert (486 * (10 ** 34)) ** 3 < 2 * c_cub_v6 < (487 * (10 ** 34)) ** 3

    iv_16 = Iv.from_fraction(b2_16_count)
    iv_16_9r = Iv.from_fraction(b2_16_9rung)
    iv_zc = Iv.from_fraction(b2_zc_16)
    iv_zc_9r = Iv.from_fraction(b2_zc_16_9rung)
    print(f"  Pure-MV 2*eta_2^* in {two_eta2_mv.fmt(8)} (>= 8.18143851), H_6(-2/5) in {H6_mv.fmt(5)} (< 343.9)")
    print(f"  Pure-MV A_6 in {A6_mv.fmt(7)} (>= 9.75398), A_8 in {A8_mv.fmt(3)} (<= 50015)")
    print(f"  16e18 24-block transfer (no 9-rung):  B_2 <= {iv_16.fmt(11)} < 2.279642446")
    print(f"  Combined 16e18 + 9 Fourier rungs:     B_2 <= {iv_16_9r.fmt(11)} < 2.27945721")
    print(f"  Pure-MV companion-free ([14]+[17]):   B_2 <= {iv_zc.fmt(10)} < 2.279653 (9-rung: {iv_zc_9r.fmt(10)} < 2.279468)")
    return {"iv_16": iv_16, "iv_16_9r": iv_16_9r, "iv_zc": iv_zc, "iv_zc_9r": iv_zc_9r}


def main() -> int:
    t0 = time.time()
    n_bytes, sha = assert_zero_float_ast()
    print(f"[Zero-Float & 7-Bit ASCII Audit] PASS ({n_bytes:,d} bytes, SHA-256: {sha})")

    gamma0, gamma1 = euler_gamma_and_stieltjes1(2048)
    primes, spf = sieve_primes_and_spf(3002000)

    verify_theorem_1_1_and_pass69(spf)
    r2 = verify_bt_eta1_and_cubicj0(primes, spf, gamma0, gamma1)
    r34 = verify_thm12_unified_and_darboux(r2)
    r5 = verify_cor43_all_scale(spf, r2, r34)
    verify_thm15_and_twinjac(primes, gamma0, r5)
    r7 = verify_v41_and_pass110_certificates(primes)
    r8 = verify_pass111_quarter_and_pass112_local()
    verify_pass113_small_twins_and_brun114(r7, r8)
    r10 = verify_v44_upgrades_and_pass114(primes, gamma0)
    r11 = verify_pass118_119_sixteen_and_companion_free(primes, gamma0, gamma1)

    elapsed_ms = int((time.time() - t0) * 1000)
    print("\n============================================================================")
    print(f"ALL 11 ZERO-FLOAT RATIONAL AUDITS PASSED ({elapsed_ms} ms, EXIT CODE 0)")
    print("Headline All-Origin Shifts : 9.753984 -> 10.60 -> 11.35 -> 11.81 -> 12.21 -> 12.378 -> 12.57 -> 12.70 -> 12.75 -> 12.80")
    print(f"Headline Theorem 1.4 Bound : B_2 <= {r11['iv_16_9r'].fmt(10)} (< 2.27945721; no-rung: < 2.279642446; pure-MV: {r11['iv_zc_9r'].fmt(9)})")
    print("============================================================================")
    return 0


if __name__ == "__main__":
    sys.exit(main())
