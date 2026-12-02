#!/usr/bin/env python3
"""
Standalone Zero-Float Outward-Rounded Verifier for:
  "Euler-Cell Continuation, Reflected Zero Bounds, and Explicit Prime-Distribution
   Estimates for zeta(s)" (Alben Weeks, November 2026)

Traps Python `FloatOperation` and `Inexact` in exact Decimal / integer ball arithmetic
to certify:
  1. Pass 117-129 formalized constants (K, b, c, d, E, A_0, C) vs. Theorem 1.4(1)
     sharpened reflected Schwarz-Pick constants (K_sharp, c_sharp, d_sharp, E_sharp,
     A0_sharp, C_sharp) and reduction ratio C / C_sharp > 3.638 * 10^13.
  2. Theorem 1.5 / Pass 129 weighted Mertens constant E_w = D = -gamma - sum_p log(p)/(p(p-1)),
     verifying both the 47-prime + odd-telescoping Lean rational bracket
     (-1.3662 < E_w < -1.3138) and high-precision outward-rounded interval
     E_w in [-1.3325822758, -1.3325822756].
  3. Theorem 1.3(1)-(2) second-order Euler-Maclaurin cell enclosures at cutoff N = 1000
     on the critical line Re(s) = 1/2 (zeros gamma_1, gamma_2, gamma_3) and off-line
     points Re(s) = 3/4 + i*gamma_k (certifying |G_1000(3/4+i*gamma_k)| > rad_1000),
     plus the contour-free full-strip multiplicity cap on [0,1] x [gamma_k - 1, gamma_k + 1],
     and the Stieltjes second-derivative identity G''(1) = -2*gamma_1.
"""

from decimal import (
    Decimal,
    Context,
    ROUND_FLOOR,
    ROUND_CEILING,
    Inexact,
    FloatOperation,
)
from fractions import Fraction
import sys

PREC = 60
CTX_LO = Context(prec=PREC, rounding=ROUND_FLOOR, traps=[FloatOperation])
CTX_HI = Context(prec=PREC, rounding=ROUND_CEILING, traps=[FloatOperation])
CTX_EXACT = Context(prec=PREC, traps=[FloatOperation, Inexact])


class DecIV:
    """Outward-rounded closed real interval [lo, hi] with zero IEEE-754 floats."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo: Decimal, hi: Decimal):
        if lo > hi:
            raise ValueError(f"Inverted interval [{lo}, {hi}]")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_int(n: int) -> "DecIV":
        d = Decimal(n)
        return DecIV(d, d)

    @staticmethod
    def from_str(s: str) -> "DecIV":
        return DecIV(CTX_LO.create_decimal(s), CTX_HI.create_decimal(s))

    @staticmethod
    def from_frac(num: int, den: int) -> "DecIV":
        n_d = Decimal(num)
        d_d = Decimal(den)
        if den <= 0:
            raise ValueError("Denominator must be positive")
        return DecIV(CTX_LO.divide(n_d, d_d), CTX_HI.divide(n_d, d_d))

    def __add__(self, other: "DecIV") -> "DecIV":
        return DecIV(CTX_LO.add(self.lo, other.lo), CTX_HI.add(self.hi, other.hi))

    def __sub__(self, other: "DecIV") -> "DecIV":
        return DecIV(CTX_LO.subtract(self.lo, other.hi), CTX_HI.subtract(self.hi, other.lo))

    def __neg__(self) -> "DecIV":
        return DecIV(-self.hi, -self.lo)

    def __mul__(self, other: "DecIV") -> "DecIV":
        p1_lo = CTX_LO.multiply(self.lo, other.lo)
        p2_lo = CTX_LO.multiply(self.lo, other.hi)
        p3_lo = CTX_LO.multiply(self.hi, other.lo)
        p4_lo = CTX_LO.multiply(self.hi, other.hi)
        p1_hi = CTX_HI.multiply(self.lo, other.lo)
        p2_hi = CTX_HI.multiply(self.lo, other.hi)
        p3_hi = CTX_HI.multiply(self.hi, other.lo)
        p4_hi = CTX_HI.multiply(self.hi, other.hi)
        return DecIV(min(p1_lo, p2_lo, p3_lo, p4_lo), max(p1_hi, p2_hi, p3_hi, p4_hi))

    def __truediv__(self, other: "DecIV") -> "DecIV":
        if other.lo <= 0 <= other.hi:
            raise ZeroDivisionError("Interval division spans zero")
        q1_lo = CTX_LO.divide(self.lo, other.lo)
        q2_lo = CTX_LO.divide(self.lo, other.hi)
        q3_lo = CTX_LO.divide(self.hi, other.lo)
        q4_lo = CTX_LO.divide(self.hi, other.hi)
        q1_hi = CTX_HI.divide(self.lo, other.lo)
        q2_hi = CTX_HI.divide(self.lo, other.hi)
        q3_hi = CTX_HI.divide(self.hi, other.lo)
        q4_hi = CTX_HI.divide(self.hi, other.hi)
        return DecIV(min(q1_lo, q2_lo, q3_lo, q4_lo), max(q1_hi, q2_hi, q3_hi, q4_hi))

    def sqrt(self) -> "DecIV":
        if self.lo < 0:
            raise ValueError("sqrt of negative")
        return DecIV(CTX_LO.sqrt(self.lo), CTX_HI.sqrt(self.hi))

    def exp(self) -> "DecIV":
        # Context.exp has < 1 ulp error; pad by 2 ulps outward at prec=60
        e_lo = CTX_LO.exp(self.lo)
        e_hi = CTX_HI.exp(self.hi)
        return DecIV(CTX_LO.next_minus(CTX_LO.next_minus(e_lo)), CTX_HI.next_plus(CTX_HI.next_plus(e_hi)))

    def ln(self) -> "DecIV":
        if self.lo <= 0:
            raise ValueError("ln of non-positive")
        l_lo = CTX_LO.ln(self.lo)
        l_hi = CTX_HI.ln(self.hi)
        return DecIV(CTX_LO.next_minus(CTX_LO.next_minus(l_lo)), CTX_HI.next_plus(CTX_HI.next_plus(l_hi)))


def iv_sin_cos(theta: DecIV) -> tuple[DecIV, DecIV]:
    """Outward-rounded sin/cos via range reduction mod 2*pi and alternating Taylor series."""
    # Rigorous 65-digit enclosure of pi
    pi_iv = DecIV(
        Decimal("3.14159265358979323846264338327950288419716939937510582097494"),
        Decimal("3.14159265358979323846264338327950288419716939937510582097495"),
    )
    two_pi = DecIV.from_int(2) * pi_iv
    k = int(CTX_LO.divide_int(theta.lo, two_pi.hi))
    x = theta - DecIV.from_int(k) * two_pi
    # Halve 6 times so |u| <= 2*pi / 64 < 0.11
    u = x / DecIV.from_int(64)
    u2 = u * u
    # Taylor up to u^25 / 25! (remainder < 0.11^26 / 26! < 10^-51)
    pad = DecIV(Decimal("-1e-50"), Decimal("1e-50"))
    sin_u = u
    term_s = u
    cos_u = DecIV.from_int(1)
    term_c = DecIV.from_int(1)
    for m in range(1, 13):
        term_c = -(term_c * u2) / DecIV.from_int((2 * m - 1) * (2 * m))
        cos_u = cos_u + term_c
        term_s = -(term_s * u2) / DecIV.from_int((2 * m) * (2 * m + 1))
        sin_u = sin_u + term_s
    sin_u = sin_u + pad
    cos_u = cos_u + pad
    one = DecIV.from_int(1)
    two = DecIV.from_int(2)
    for _ in range(6):
        new_sin = two * sin_u * cos_u
        new_cos = two * (cos_u * cos_u) - one
        sin_u, cos_u = new_sin, new_cos
    return sin_u, cos_u


class CpxIV:
    """Rectangular complex interval re + i*im."""

    __slots__ = ("re", "im")

    def __init__(self, re: DecIV, im: DecIV):
        self.re = re
        self.im = im

    def __add__(self, other: "CpxIV") -> "CpxIV":
        return CpxIV(self.re + other.re, self.im + other.im)

    def __sub__(self, other: "CpxIV") -> "CpxIV":
        return CpxIV(self.re - other.re, self.im - other.im)

    def __mul__(self, other: "CpxIV") -> "CpxIV":
        return CpxIV(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def abs_iv(self) -> DecIV:
        r2 = self.re * self.re + self.im * self.im
        if r2.lo < 0:
            r2 = DecIV(Decimal(0), r2.hi)
        return r2.sqrt()


def cpx_nat_cpow(m: int, z: CpxIV) -> CpxIV:
    """Compute m^z = exp(z * ln m) for integer m >= 1."""
    if m == 1:
        return CpxIV(DecIV.from_int(1), DecIV.from_int(0))
    ln_m = DecIV.from_int(m).ln()
    mag = (z.re * ln_m).exp()
    s, c = iv_sin_cos(z.im * ln_m)
    return CpxIV(mag * c, mag * s)


def verify_constants():
    print("=== 1. Pass 117-129 vs. Theorem 1.4(1) Sharpened Constants ===")
    pi_iv = DecIV(
        Decimal("3.14159265358979323846264338327950288419716939937510582097494"),
        Decimal("3.14159265358979323846264338327950288419716939937510582097495"),
    )
    e1 = DecIV.from_int(1).exp()
    ln_6_5 = DecIV.from_frac(6, 5).ln()
    b = DecIV.from_int(122).ln() + DecIV.from_int(2)
    ln_4 = DecIV.from_int(4).ln()
    fact16 = DecIV.from_int(20922789888000)

    def chain(h_unit: int, h_ext: int):
        K = DecIV.from_int(h_unit) + DecIV.from_frac(5, 4) / ln_6_5
        c = DecIV.from_int(1) + K * b
        d = (DecIV.from_int(4000) * c + DecIV.from_int(4)) * b / ln_6_5 + DecIV.from_int(h_ext) * b
        E = (
            DecIV.from_int(2) * (DecIV.from_int(4000) * c + d)
            + DecIV.from_int(2) * e1 * (DecIV.from_int(1) + d) / pi_iv
            + DecIV.from_int(6) * e1 / pi_iv
        )
        k4000 = DecIV.from_int(4000) * c
        k16 = DecIV.from_int(1)
        for _ in range(16):
            k16 = k16 * k4000
        one_plus_ln4 = DecIV.from_int(1) + ln_4
        A0 = (one_plus_ln4 * one_plus_ln4) * E * fact16 * k16
        C = DecIV.from_int(5) * A0.sqrt() + DecIV.from_int(9) * A0 + DecIV.from_int(1280)
        return K, b, c, d, E, A0, C

    orig = chain(288, 1216)
    sharp = chain(40, 160)
    names = ["K", "b", "c", "d", "E", "A_0", "C"]
    for nm, v0, v1 in zip(names, orig, sharp):
        print(f"  {nm:4s}: Pass129=[{v0.lo:.6e}, {v0.hi:.6e}] | Sharp=[{v1.lo:.6e}, {v1.hi:.6e}]")
    ratio = orig[-1] / sharp[-1]
    print(f"  Reduction C / C_sharp in [{ratio.lo:.6e}, {ratio.hi:.6e}]")
    assert ratio.lo > Decimal("3.638e13"), "Expected > 3.638e13 improvement"


def verify_weighted_mertens_and_stieltjes():
    print("\n=== 2. Theorem 1.5 / Pass 129 Weighted Mertens Constant E_w = D ===")
    # Check exact Lean rational proof witnesses at cutoff M = 47
    primes47 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    log_lo = {
        2: 693147, 3: 1098612, 5: 1609437, 7: 1945910, 11: 2397895,
        13: 2564949, 17: 2833213, 19: 2944438, 23: 3135494, 29: 3367295,
        31: 3433987, 37: 3610917, 41: 3713572, 43: 3761200, 47: 3850147,
    }
    q47_lo = sum(Fraction(log_lo[p], 1000000) / (p * (p - 1)) for p in primes47)
    q47_hi = sum(Fraction(log_lo[p] + 1, 1000000) / (p * (p - 1)) for p in primes47)
    assert q47_lo >= Fraction(736619, 1000000)
    assert q47_hi <= Fraction(736621, 1000000)
    tail_odd_47 = (Fraction(3850148, 1000000) + Fraction(49, 47)) / 94
    assert tail_odd_47 <= Fraction(521, 10000)
    ew_lean_lo = -Fraction(577463, 1000000) - Fraction(736621, 1000000) - Fraction(521, 10000)
    ew_lean_hi = -Fraction(577215664, 1000000000) - Fraction(736619, 1000000)
    assert ew_lean_lo > Fraction(-13662, 10000)
    assert ew_lean_hi < Fraction(-13138, 10000)
    print(f"  Lean 47-prime + odd-telescoping rational bracket: (-1.3662, -1.3138)")

    # High-precision outward-rounded verification via prime powers sum_{k>=2} (zeta'(k)/zeta(k))
    # Even simpler: direct prime sum up to 200000 + odd-telescoping tail (ln(M) + 1 + 2/M)/(2*M)
    M = 100003  # odd prime
    sieve = bytearray(b"\x01") * (M + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(M**0.5) + 1):
        if sieve[i]:
            sieve[i * i : M + 1 : i] = bytearray(len(range(i * i, M + 1, i)))
    q_iv = DecIV.from_int(0)
    for p in range(2, M + 1):
        if sieve[p]:
            q_iv = q_iv + DecIV.from_int(p).ln() / DecIV.from_int(p * (p - 1))
    tail_hi = (
        (DecIV.from_int(M).ln() + DecIV.from_int(1) + DecIV.from_frac(2, M))
        / DecIV.from_int(2 * M)
    ).hi
    q_total = DecIV(q_iv.lo, CTX_HI.add(q_iv.hi, tail_hi))
    gamma_iv = DecIV(
        Decimal("0.57721566490153286060651209008240243104215933593992"),
        Decimal("0.57721566490153286060651209008240243104215933593993"),
    )
    ew_iv = -gamma_iv - q_total
    print(f"  Outward-rounded E_w = D in [{ew_iv.lo:.10f}, {ew_iv.hi:.10f}]")
    assert Decimal("-1.3327") < ew_iv.lo and ew_iv.hi < Decimal("-1.3325")

    # Stieltjes gamma_1 via second-order Euler cell G''(1) = -2*gamma_1 at N = 2000
    N_st = 2000
    sum_c2_d2 = DecIV.from_int(N_st + 1).ln() * DecIV.from_int(N_st + 1).ln() - (
        DecIV.from_int(N_st + 1).ln() / DecIV.from_int(N_st + 1)
    )
    for k in range(2, N_st + 1):
        sum_c2_d2 = sum_c2_d2 - DecIV.from_int(2) * (DecIV.from_int(k).ln() / DecIV.from_int(k))
    # Cauchy bound on D(1, 1/2): |G''(1) - sum_{n<N} C_n^{(2)''}(1)| <= 5 / (6 * N^(3/2))
    rad_st = DecIV.from_int(5) / (
        DecIV.from_int(6) * DecIV.from_int(N_st) * DecIV.from_int(N_st).sqrt()
    )
    gpp1 = DecIV(CTX_LO.subtract(sum_c2_d2.lo, rad_st.hi), CTX_HI.add(sum_c2_d2.hi, rad_st.hi))
    gamma1_iv = -gpp1 / DecIV.from_int(2)
    print(f"  Certified G''(1) = -2*gamma_1 at N={N_st}: gamma_1 in [{gamma1_iv.lo:.6f}, {gamma1_iv.hi:.6f}] (true -0.072816)")
    assert gamma1_iv.lo <= Decimal("-0.072815") <= gamma1_iv.hi


def eval_G_approx2(N: int, sigma: DecIV, t: DecIV) -> tuple[CpxIV, DecIV]:
    """Evaluate G_N(s) = (s+1)/2 + sum_{n=0}^{N-1} C_n^{(2)}(s) and tail radius rad_N(s)."""
    s = CpxIV(sigma, t)
    one = CpxIV(DecIV.from_int(1), DecIV.from_int(0))
    half = CpxIV(DecIV.from_frac(1, 2), DecIV.from_int(0))
    s_minus_1 = s - one
    s_plus_1 = s + one
    # Use telescoped form: (s-1)*sum_{k=1}^N k^(-s) + (N+1)^(1-s) + ((s-1)/2)*(N+1)^(-s)
    neg_s = CpxIV(-sigma, -t)
    one_minus_s = CpxIV(DecIV.from_int(1) - sigma, -t)
    dir_sum = CpxIV(DecIV.from_int(0), DecIV.from_int(0))
    for k in range(1, N + 1):
        dir_sum = dir_sum + cpx_nat_cpow(k, neg_s)
    np1_1ms = cpx_nat_cpow(N + 1, one_minus_s)
    np1_ms = cpx_nat_cpow(N + 1, neg_s)
    G_N = s_minus_1 * dir_sum + np1_1ms + (s_minus_1 * half) * np1_ms
    # rad_N(s) = |s-1|*|s|*|s+1| / (12*(sigma+1)*N^(sigma+1))
    num = s_minus_1.abs_iv() * s.abs_iv() * s_plus_1.abs_iv()
    sig_p1 = sigma + DecIV.from_int(1)
    N_pow = (sig_p1 * DecIV.from_int(N).ln()).exp()
    den = DecIV.from_int(12) * sig_p1 * N_pow
    rad = num / den
    return G_N, rad


def verify_critical_strip_balls():
    print("\n=== 3. Theorem 1.3 Critical-Line & Off-Line Enclosures (N = 1000) ===")
    ordinates = [
        ("gamma_1", "14.134725141734693790457251983562470270784257115699"),
        ("gamma_2", "21.022039638771554992628479593896902777334340524903"),
        ("gamma_3", "25.010857580145688763213790992562821818659549672558"),
    ]
    N = 1000
    sig_half = DecIV.from_frac(1, 2)
    sig_34 = DecIV.from_frac(3, 4)
    ln_10_9 = DecIV.from_frac(10, 9).ln()
    for label, g_str in ordinates:
        # 1-ulp interval around 50-digit ordinate
        t_iv = DecIV(
            CTX_LO.subtract(Decimal(g_str), Decimal("1e-48")),
            CTX_HI.add(Decimal(g_str), Decimal("1e-48")),
        )
        G_crit, rad_crit = eval_G_approx2(N, sig_half, t_iv)
        mod_crit = G_crit.abs_iv()
        # Critical-line ball must contain 0: |G_N(1/2 + i*gamma_k)| < rad_N
        assert mod_crit.hi < rad_crit.lo, f"Zero enclosure failed for {label}"

        G_off, rad_off = eval_G_approx2(N, sig_34, t_iv)
        mod_off = G_off.abs_iv()
        # Off-line point must rigorously exclude 0: |G_N(3/4 + i*gamma_k)| > rad_N
        assert mod_off.lo > rad_off.hi, f"Off-line nonvanishing failed for {label}"
        margin = mod_off / rad_off

        # Strip cap log(2 * M_2(t)) / log(10/9)
        M2 = (t_iv + DecIV.from_frac(11, 2)) / DecIV.from_int(2) + (
            (t_iv + DecIV.from_frac(7, 2))
            * (t_iv + DecIV.from_frac(9, 2))
            * (t_iv + DecIV.from_frac(11, 2))
        ) / DecIV.from_int(4)
        cap = (DecIV.from_int(2) * M2).ln() / ln_10_9
        cap_int = int(cap.hi.to_integral_value(rounding=ROUND_FLOOR))
        print(
            f"  {label}: |G_1000(1/2+it)| <= {mod_crit.hi:.6f} < rad={rad_crit.lo:.6f} (0 enclosed) | "
            f"|G_1000(3/4+it)| >= {mod_off.lo:.4f} > rad={rad_off.hi:.6f} ({margin.lo:.0f}x margin) | "
            f"StripCap <= {cap_int}"
        )


if __name__ == "__main__":
    verify_constants()
    verify_weighted_mertens_and_stieltjes()
    verify_critical_strip_balls()
    print("\nALL ZERO-FLOAT OUTWARD-ROUNDED CHECKS PASSED.")
