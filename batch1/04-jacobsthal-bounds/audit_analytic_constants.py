"""Outward-rounded Decimal interval audit for V2.50:
  1. First-principles enclosure of Euler's constant gamma via trapezoid and midpoint
     convexity bounds at N = 10,000:
       0.577215664 < H_10000 - ln(10000) - 1/20000 <= gamma
                   <= H_10000 - ln(10000 + 1/2) < 0.577215666,
     paired with 2 * e^(-gamma) * sigma_k(s) = (4/s)*ln(s-1) - 2*eps_k*C_2*e^(2-s-gamma).
  2. Extended 9-rung Mertens ratio step ladder (Lemma 3.1) plus BJS25 Lemma 17 global
     prime-harmonic lower bound delta_BJS <= 1.61e-7.
  3. Baseline theta = 1 Mod-30 wheel Rosser-Iwaniec support majorant (Lemma 3.4) and
     outward-rounded verification of the theta = 1 fallback bounds.
  4. Upgraded theta = 3/2 log-damped support contraction (Lemma 3.5):
       M_{>=7}(p, p^s) <= (21/100) * w_{3/2}(p, s) at p = 13, and
       M_{>=7}(z, z^s) <= (1/5) * w_{3/2}(z, s) for all primes p >= 11 (p != 13) and all real z >= 241.
  5. Closed-form tilted theta = 7/4 (alpha = 9/10) support contraction (Lemma 3.7):
       M_{>=7}(z, z^s) <= (5/4) * e^(-(9/10)(s - 2)) * z^s / (s * ln z)^(7/4)
     across all primes p >= 11 and all real z >= 241, approaching the exact L^1(2, inf)-
     conserving Perron-Frobenius barrier theta* = 2 (Proposition 3.6).
  6. Unified schedules (Proposition 3.9) with published BJS25 IJNT/v6 Table 1 primary constants
     (and preprint v4 Table 1 fallback constants), per-window p_x -> omega(m) index and pure-power
     transfers via exact primes (x <= 11,080), Axler (2019, Cor. 3.5), and Visser (2025,
     arXiv:2504.14458) + first-principles Li_3 lower bound, plus Corollary 1.5 explicit
     variable-exponent s(x) = 2 + 60 / (log log(t + 16))^2 quadratic-limit bounds.

Python 3 standard library only (`bisect`, `decimal`, `fractions`, `json`, `pathlib`, `time`).
Zero IEEE-754 floating-point operations are used anywhere in this file.
"""
import bisect
from decimal import Context, Decimal, Inexact, ROUND_CEILING, ROUND_FLOOR, getcontext

# Trap any accidental ambient nearest-even Decimal rounding outside explicit directed contexts:
getcontext().prec = 100
getcontext().traps[Inexact] = True
from fractions import Fraction
import json
import math
from pathlib import Path
import time

BASE = Path(__file__).resolve().parent

PREC = 80
CTX_LO = Context(prec=PREC, rounding=ROUND_FLOOR)
CTX_HI = Context(prec=PREC, rounding=ROUND_CEILING)

PREC_FAST = 28
CTX28_LO = Context(prec=PREC_FAST, rounding=ROUND_FLOOR)
CTX28_HI = Context(prec=PREC_FAST, rounding=ROUND_CEILING)


class IV:
    """Closed real interval [lo, hi] with 80-digit directed outward Decimal rounding."""
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi=None):
        if isinstance(lo, IV):
            self.lo, self.hi = lo.lo, lo.hi
            return
        if hi is None:
            d = Decimal(lo) if not isinstance(lo, Decimal) else lo
            self.lo, self.hi = d, d
        else:
            d_lo = Decimal(lo) if not isinstance(lo, Decimal) else lo
            d_hi = Decimal(hi) if not isinstance(hi, Decimal) else hi
            if d_lo > d_hi:
                raise ValueError(f'Inverted interval [{d_lo}, {d_hi}]')
            self.lo, self.hi = d_lo, d_hi

    @staticmethod
    def frac(num, den):
        n, d = Decimal(num), Decimal(den)
        if d <= 0:
            raise ValueError('Denominator must be positive')
        return IV(CTX_LO.divide(n, d), CTX_HI.divide(n, d))

    def __add__(self, other):
        o = IV(other)
        return IV(CTX_LO.add(self.lo, o.lo), CTX_HI.add(self.hi, o.hi))

    def __radd__(self, other):
        return IV(other).__add__(self)

    def __sub__(self, other):
        o = IV(other)
        return IV(CTX_LO.subtract(self.lo, o.hi), CTX_HI.subtract(self.hi, o.lo))

    def __rsub__(self, other):
        return IV(other).__sub__(self)

    def __mul__(self, other):
        o = IV(other)
        lo_p = [
            CTX_LO.multiply(self.lo, o.lo), CTX_LO.multiply(self.lo, o.hi),
            CTX_LO.multiply(self.hi, o.lo), CTX_LO.multiply(self.hi, o.hi),
        ]
        hi_p = [
            CTX_HI.multiply(self.lo, o.lo), CTX_HI.multiply(self.lo, o.hi),
            CTX_HI.multiply(self.hi, o.lo), CTX_HI.multiply(self.hi, o.hi),
        ]
        return IV(min(lo_p), max(hi_p))

    def __rmul__(self, other):
        return IV(other).__mul__(self)

    def __truediv__(self, other):
        o = IV(other)
        if o.lo <= 0 <= o.hi:
            raise ZeroDivisionError('Interval division spans zero')
        inv = IV(CTX_LO.divide(Decimal(1), o.hi), CTX_HI.divide(Decimal(1), o.lo))
        return self * inv

    def sqrt(self):
        if self.lo < 0:
            raise ValueError('Negative sqrt')
        s_lo = CTX_LO.sqrt(self.lo)
        s_hi = CTX_HI.sqrt(self.hi)
        while CTX_HI.multiply(s_lo, s_lo) > self.lo and s_lo > 0:
            s_lo = CTX_LO.subtract(s_lo, Decimal('1e-78'))
        while CTX_LO.multiply(s_hi, s_hi) < self.hi:
            s_hi = CTX_HI.add(s_hi, Decimal('1e-78'))
        return IV(s_lo, s_hi)

    def qrt(self):
        return self.sqrt().sqrt()


def exp_scalar_iv(x_dec):
    scale_steps = 12
    u = IV.frac(1, 1 << scale_steps) * IV(x_dec)
    if u.hi.copy_abs() >= Decimal('0.05') or u.lo.copy_abs() >= Decimal('0.05'):
        raise ValueError(f'Argument {x_dec} out of scaled Taylor range')
    total = IV(1)
    term = IV(1)
    for k in range(1, 37):
        term = (term * u) / IV(k)
        total = total + term
    pad = Decimal('1e-70')
    res = IV(CTX_LO.subtract(total.lo, pad), CTX_HI.add(total.hi, pad))
    for _ in range(scale_steps):
        res = res * res
    return res


def exp_iv(iv):
    iv = IV(iv)
    return IV(exp_scalar_iv(iv.lo).lo, exp_scalar_iv(iv.hi).hi)


def ln_scalar_iv(y_dec):
    if y_dec <= 0:
        raise ValueError('Non-positive ln argument')
    cur = IV(y_dec)
    steps = 15
    for _ in range(steps):
        cur = cur.sqrt()
    w = (cur - IV(1)) / (cur + IV(1))
    if w.hi.copy_abs() >= Decimal('0.01') or w.lo.copy_abs() >= Decimal('0.01'):
        raise ValueError('artanh argument out of range')
    w2 = w * w
    power = w
    series = w
    for k in range(1, 22):
        power = power * w2
        series = series + power / IV(2 * k + 1)
    two_series = IV(2) * series
    pad = Decimal('1e-72')
    enclosure = IV(CTX_LO.subtract(two_series.lo, pad), CTX_HI.add(two_series.hi, pad))
    return IV(1 << steps) * enclosure


def ln_iv(iv):
    iv = IV(iv)
    return IV(ln_scalar_iv(iv.lo).lo, ln_scalar_iv(iv.hi).hi)



def ln_any_iv(iv):
    iv = IV(iv)
    ln2 = ln_iv(IV(2))

    def _one(d):
        k = 0
        cur = IV(d)
        two = IV(2)
        while cur.hi > Decimal(4):
            cur = cur / two
            k += 1
        while cur.lo < Decimal('0.5'):
            cur = cur * two
            k -= 1
        return ln_iv(cur) + IV(k) * ln2

    return IV(_one(iv.lo).lo, _one(iv.hi).hi)


def pow_iv(base_iv, exp_frac_iv):
    return exp_iv(IV(exp_frac_iv) * ln_iv(base_iv))


def atan_small_scalar_iv(x_dec, n_terms=40):
    if x_dec < 0 or x_dec > Decimal('0.25'):
        raise ValueError('atan_small_scalar_iv out of [0, 1/4]')
    if x_dec == 0:
        return IV(0)
    x = IV(x_dec)
    x2 = x * x
    pwr = x
    tot = x
    for k in range(1, n_terms):
        pwr = pwr * x2
        term = pwr / IV(2 * k + 1)
        if k % 2 == 1:
            tot = tot - term
        else:
            tot = tot + term
    pwr = pwr * x2
    rem = (pwr / IV(2 * n_terms + 1)).hi
    return IV(CTX_LO.subtract(tot.lo, rem), CTX_HI.add(tot.hi, rem))


def atan_scalar_iv(x_dec):
    if x_dec < 0:
        r = atan_scalar_iv(x_dec.copy_negate())
        return IV(r.hi.copy_negate(), r.lo.copy_negate())
    if x_dec == 0:
        return IV(0)
    u = IV(x_dec)
    for _ in range(3):
        u = u / (IV(1) + (IV(1) + u * u).sqrt())
    lo_part = atan_small_scalar_iv(u.lo, 40)
    hi_part = atan_small_scalar_iv(u.hi, 40)
    return IV(8) * IV(lo_part.lo, hi_part.hi)


def atan_iv(iv):
    iv = IV(iv)
    return IV(atan_scalar_iv(iv.lo).lo, atan_scalar_iv(iv.hi).hi)


def exp28_up(x_dec):
    v = CTX28_HI.exp(x_dec)
    return CTX28_HI.add(v, CTX28_HI.add(CTX28_HI.multiply(v, Decimal('1e-24')), Decimal('1e-26')))


def exp28_dn(x_dec):
    v = CTX28_LO.exp(x_dec)
    sub = CTX28_HI.add(CTX28_HI.multiply(v, Decimal('1e-24')), Decimal('1e-26'))
    res = CTX28_LO.subtract(v, sub)
    return res if res > 0 else Decimal(0)


def ln28_up(d_dec):
    return CTX28_HI.add(CTX28_HI.ln(d_dec), Decimal('1e-25'))


def ln28_dn(d_dec):
    return CTX28_LO.subtract(CTX28_LO.ln(d_dec), Decimal('1e-25'))


def sqrt28_up(d_dec):
    return CTX28_HI.add(CTX28_HI.sqrt(d_dec), Decimal('1e-25'))


def sqrt28_dn(d_dec):
    if d_dec <= 0:
        return Decimal(0)
    r = CTX28_LO.subtract(CTX28_LO.sqrt(d_dec), Decimal('1e-25'))
    return r if r > 0 else Decimal(0)


def qrt28_up(d_dec):
    return sqrt28_up(sqrt28_up(d_dec))


def qrt28_dn(d_dec):
    return sqrt28_dn(sqrt28_dn(d_dec))


def pow74_28_up(d_dec):
    s = sqrt28_up(d_dec)
    return CTX28_HI.multiply(d_dec, CTX28_HI.multiply(s, sqrt28_up(s)))


def pow74_28_dn(d_dec):
    s = sqrt28_dn(d_dec)
    return CTX28_LO.multiply(d_dec, CTX28_LO.multiply(s, sqrt28_dn(s)))


def atan28_bounds(x_dec):
    if x_dec <= 0:
        return Decimal(0), Decimal(0)
    u_lo, u_hi = x_dec, x_dec
    for _ in range(3):
        den_hi = CTX28_HI.add(Decimal(1), sqrt28_up(CTX28_HI.add(Decimal(1), CTX28_HI.multiply(u_hi, u_hi))))
        den_lo = CTX28_LO.add(Decimal(1), sqrt28_dn(CTX28_LO.add(Decimal(1), CTX28_LO.multiply(u_lo, u_lo))))
        u_lo, u_hi = CTX28_LO.divide(u_lo, den_hi), CTX28_HI.divide(u_hi, den_lo)

    def eval_s(u):
        u2_hi = CTX28_HI.multiply(u, u)
        u2_lo = CTX28_LO.multiply(u, u)
        p_lo, p_hi, t_lo, t_hi = u, u, u, u
        for k in range(1, 18):
            p_lo = CTX28_LO.multiply(p_lo, u2_lo)
            p_hi = CTX28_HI.multiply(p_hi, u2_hi)
            dk = Decimal(2 * k + 1)
            if k % 2 == 1:
                t_lo = CTX28_LO.subtract(t_lo, CTX28_HI.divide(p_hi, dk))
                t_hi = CTX28_HI.subtract(t_hi, CTX28_LO.divide(p_lo, dk))
            else:
                t_lo = CTX28_LO.add(t_lo, CTX28_LO.divide(p_lo, dk))
                t_hi = CTX28_HI.add(t_hi, CTX28_HI.divide(p_hi, dk))
        rem = Decimal('1e-26')
        return CTX28_LO.subtract(t_lo, rem), CTX28_HI.add(t_hi, rem)

    lo1, _ = eval_s(u_lo)
    _, hi1 = eval_s(u_hi)
    return CTX28_LO.multiply(Decimal(8), lo1), CTX28_HI.multiply(Decimal(8), hi1)


def primes_upto(limit):
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[0:2] = b'\x00\x00'
    p = 2
    while p * p <= limit:
        if sieve[p]:
            sieve[p * p:limit + 1:p] = b'\x00' * (((limit - p * p) // p) + 1)
        p += 1
    return [i for i, v in enumerate(sieve) if v]


def fmt_lo(iv):
    return str(CTX_LO.quantize(iv.lo, Decimal('1e-8')))


def fmt_hi(iv):
    return str(CTX_HI.quantize(iv.hi, Decimal('1e-8')))


def audit_gamma_and_codd():
    h_sum = IV(0)
    for k in range(1, 10001):
        h_sum = h_sum + IV.frac(1, k)
    gamma_lo_iv = h_sum - ln_iv(IV(10000)) - IV.frac(1, 20000)
    gamma_hi_iv = h_sum - ln_iv(IV.frac(20001, 2))
    assert gamma_lo_iv.lo > Decimal('0.577215664')
    assert gamma_hi_iv.hi < Decimal('0.577215666')

    odd_h = IV(0)
    for k in range(1, 34):
        odd_h = odd_h + IV.frac(1, 2 * k - 1)
    c_odd_iv = odd_h - IV.frac(1, 2) * ln_iv(IV(67))
    assert c_odd_iv.lo > Decimal('0.6276816116')
    # Cross-check against SiblingExports47.export_euler_gamma_bounds47:
    gamma47_lo = Decimal('0.577215664901523')
    gamma47_hi = Decimal('0.577215664901538')
    assert gamma_lo_iv.lo < gamma47_lo < gamma47_hi < gamma_hi_iv.hi
    return {
        'gamma_first_principles_N10000_lower': fmt_lo(gamma_lo_iv),
        'gamma_first_principles_N10000_upper': fmt_hi(gamma_hi_iv),
        'gamma_sibling_exports47_enclosure': [str(gamma47_lo), str(gamma47_hi)],
        'gamma_certified_rational_lower': str(gamma47_lo),
        'c_odd_33_lower': fmt_lo(c_odd_iv),
    }


def audit_mertens_9_rungs_and_bjs_delta(primes_120k):
    p_cont = [p for p in primes_120k if p <= 36288]
    assert len(p_cont) == 3850 and p_cont[-1] == 36277
    prod_iv = [IV(1)] * len(p_cont)
    cur = IV(1)
    for i, p in enumerate(p_cont):
        cur = cur * IV.frac(p, p - 1)
        prod_iv[i] = cur
    ln_p = [ln_iv(IV(p)) for p in p_cont]

    pref_max_inv = [IV(0)] * len(p_cont)
    best_u = IV(0)
    for j in range(1, len(p_cont)):
        cand = ln_p[j] / prod_iv[j - 1]
        if cand.hi > best_u.hi:
            best_u = IV(min(best_u.lo, cand.lo) if j > 1 else cand.lo, cand.hi)
        pref_max_inv[j] = IV(cand.lo, best_u.hi)

    finite_sup = {3024: Decimal(0), 4328: Decimal(0), 7058: Decimal(0), 10392: Decimal(0)}
    for i in range(1, len(p_cont)):
        z_right = 36288 if i == len(p_cont) - 1 else p_cont[i + 1]
        for zk in finite_sup:
            if z_right <= zk:
                continue
            z_eff = max(zk, p_cont[i])
            ratio_hi = (prod_iv[i] * IV(pref_max_inv[i].hi)) / ln_iv(IV(z_eff))
            if ratio_hi.hi > finite_sup[zk]:
                finite_sup[zk] = ratio_hi.hi

    assert finite_sup[3024] < Decimal('1.00197')
    assert finite_sup[4328] < (IV(1) + IV.frac(1, 600)).lo
    assert finite_sup[7058] < (IV(1) + IV.frac(1, 800)).lo
    assert finite_sup[10392] < Decimal('1.001')

    def dj_mid_err(z_int):
        z_iv = IV(z_int)
        return IV(2) / (z_iv.sqrt() * ln_iv(z_iv))

    assert dj_mid_err(36288).hi < Decimal('0.001')
    assert dj_mid_err(117415).hi < Decimal('0.0005')
    assert dj_mid_err(839729).hi < Decimal('0.00016')
    assert dj_mid_err(3000000).hi < Decimal('0.000078')

    r6_asym = (IV(1) + IV.frac(841, 1000 * (22 ** 3))) / (IV(1) - IV.frac(841, 1000 * (22 ** 3))) - IV(1)
    assert r6_asym.hi < Decimal('0.00016')

    ln_4e9 = ln_iv(IV(4000000000))
    bjs_u_err_u_minus_1 = IV.frac(2964, 1000000000) / ln_4e9 + IV.frac(1, 2 * (4000000000 - 1))
    bjs_u_err = IV.frac(2964, 1000000000) / ln_4e9 + IV.frac(1, 2 * (4000000000 - 2))
    assert bjs_u_err_u_minus_1.hi <= bjs_u_err.hi
    assert bjs_u_err.hi < Decimal('1.342e-7')
    r7_asym = (IV(1) + IV.frac(841, 1000) / (ln_4e9 * ln_4e9 * ln_4e9)) * exp_iv(bjs_u_err) - IV(1)
    assert r7_asym.hi < Decimal('0.000078')

    ln_1e14 = IV(14) * ln_iv(IV(10))
    r8_asym = (IV(1) + IV.frac(841, 1000) / (ln_1e14 * ln_1e14 * ln_1e14)) * exp_iv(bjs_u_err) - IV(1)
    assert r8_asym.hi < Decimal('0.0000253')

    ln_1e20 = IV(20) * ln_iv(IV(10))
    r9_asym = (IV(1) + IV.frac(841, 1000) / (ln_1e20 * ln_1e20 * ln_1e20)) * exp_iv(bjs_u_err) - IV(1)
    assert r9_asym.hi < Decimal('0.0000088')

    delta_bjs = IV.frac(2964, 1000000000) / (IV(8) * ln_iv(IV(10)))
    assert delta_bjs.hi < Decimal('1.61e-7')
    # Exact integer verification of BJS25 Table 2 row n=33 repair (f_33(1)/2 > 0.69^32, <= 0.70^32):
    assert (69 ** 32) * (10 ** 21) < 6977596864357142 * (100 ** 32) < (70 ** 32) * (10 ** 21)
    # Zeta Pass 18 / v5 Mertens B_1 enclosure & harmonic tail < 1.957185e-8:
    b1_pass18_lo = Decimal('0.261497203776')
    b1_pass18_hi = Decimal('0.261497215175')
    harm_tail_pass18 = Decimal('1.957185e-8')
    assert Decimal('0.261478') < b1_pass18_lo < b1_pass18_hi < Decimal('0.261511')
    assert harm_tail_pass18 < delta_bjs.lo

    return {
        'finite_continuum_suprema_3024_to_36288': {str(k): str(CTX_HI.quantize(v, Decimal('1e-10'))) for k, v in finite_sup.items()},
        'intermediate_dj25_eq_A1_3e6': fmt_hi(dj_mid_err(3000000)),
        'bjs_lemma17_u_tail_error_above_4e9_u_minus_1': fmt_hi(bjs_u_err_u_minus_1),
        'bjs_lemma17_u_tail_error_above_4e9': fmt_hi(bjs_u_err),
        'bjs_lemma17_prime_harmonic_delta_above_1e8': str(CTX_HI.quantize(delta_bjs.hi, Decimal('1e-12'))),
        'bjs_delta_certified_cap': '1.61e-7',
        'asymptotic_rung7_above_4e9': fmt_hi(r7_asym),
        'asymptotic_rung8_above_1e14': fmt_hi(r8_asym),
        'asymptotic_rung9_above_1e20': fmt_hi(r9_asym),
    }


def q1_pass51_iv(sa_iv, sb_iv):
    ell = IV.frac(69, 10)
    ell2 = ell * ell
    delta = IV.frac(1475, 1000000)
    e0 = IV.frac(1, 2) / ell2 + delta
    c_sh = IV.frac(183, 250)
    e_m2 = exp_iv(IV(-2))
    e_m25 = exp_iv(IV.frac(-5, 2))
    e_m35 = exp_iv(IV.frac(-7, 2))
    e_m5 = exp_iv(IV(-5))
    d0 = (IV(2) + c_sh) * IV(3)
    d1 = (IV.frac(5, 2) + c_sh) * IV.frac(7, 2)
    d2 = (IV.frac(7, 2) + c_sh) * IV.frac(9, 2)
    d3 = (IV(5) + c_sh) * IV(7)
    j3_183 = (e_m2 - e_m25) / d0 + (e_m25 - e_m35) / d1 + (e_m35 - e_m5) / d2 + e_m5 / d3
    sa_m1 = sa_iv - IV(1)
    r_s = ln_iv(IV(3) / sa_m1)
    m_s = exp_iv(sb_iv) * ((e_m2 / (IV(2) + c_sh)) * r_s + j3_183)
    exp_sb_m2 = exp_iv(sb_iv - IV(2))
    p2a = exp_sb_m2 * (IV.frac(5781, 683) / (sa_iv * sa_iv * ell2) + IV.frac(250, 683) * delta)
    four_m_s = IV(4) - sa_iv
    sa2 = sa_iv * sa_iv
    sa3 = sa2 * sa_iv
    f_s = r_s / sa3 + four_m_s / (IV(3) * sa3 * sa_m1) + (four_m_s * (IV(7) * sb_iv - IV(4))) / (IV(18) * sa3 * sa_m1 * sa_m1)
    p2b = (IV.frac(3, 2) * sb_iv) * exp_sb_m2 * (delta * r_s / sa_iv + (IV(9) / ell2) * f_s)
    u_a = sa_m1 / IV(3)
    e_ua = IV(1) / (u_a * u_a * ell2) + delta
    p3a = e0 * (sa_iv / sa_m1) * exp_sb_m2 * (IV.frac(250, 683) + IV.frac(3, 2) * e_ua)
    q4 = IV.frac(1, 4) * sa_iv
    e_q4 = IV(1) / (q4 * q4 * ell2) + delta
    p3b = e_q4 * exp_sb_m2 * (four_m_s / (IV(2) * sa_m1) + (IV(3) * sa_iv / (IV(2) * sa_m1)) * e_ua)
    return m_s + p2a + p2b + p3a + p3b


def audit_support_theta1_pass51():
    assert ln_iv(IV(1009)).lo > Decimal('6.9')
    cells = [IV(2) + IV.frac(m, 500) for m in range(50)] + [IV.frac(21, 10) + IV.frac(19 * m, 2000) for m in range(201)]
    sup_q = Decimal(0)
    for i in range(len(cells) - 1):
        sa, sb = cells[i], cells[i + 1]
        if sa.lo >= Decimal(4):
            break
        if sb.hi > Decimal(4):
            sb = IV(4)
        v = q1_pass51_iv(sa, sb).hi
        if v > sup_q:
            sup_q = v
    assert sup_q <= Decimal('0.9')
    clos_real_1009 = Decimal('0.0065') + Decimal('0.0910633') * Decimal('0.9')
    assert clos_real_1009 == Decimal('0.08845697') < Decimal('0.09')
    return {
        'sup_Q_on_2_to_4': str(CTX_HI.quantize(sup_q, Decimal('1e-8'))),
        'kernel_bound_certified': '0.9',
        'prime_cutoff_coefficient': '0.0910633',
        'real_cutoff_ge_1009_coefficient': '0.08845697',
        'real_cutoff_ge_47_coefficient': '0.09',
    }


def decimal_sum_ctx(ctx, values):
    total = Decimal(0)
    for value in values:
        total = ctx.add(total, value)
    return total


def certify_theta32_moments():
    n_bins = 2000
    h_w = IV.frac(16, n_bins)
    eh = exp_iv(IV(0) - h_w)
    ew = IV(1)
    pts_mu0, pts_gk = [], []
    for i in range(n_bins + 1):
        w = IV(2) + IV.frac(16 * i, n_bins)
        sw1 = (w + IV(1)).sqrt()
        sw2 = (w + IV(2)).sqrt()
        w32 = w * w.sqrt()
        pts_mu0.append(ew * sw1 / w32)
        pts_gk.append(IV(2) * ew * (sw1 * ln_iv(sw2 + sw1) - sw2) / w32)
        ew = ew * eh
    w18 = IV(18)
    s19, s20 = IV(19).sqrt(), IV(20).sqrt()
    tail_gk = (IV(2) * s19 * ln_iv(s20 + s19) / (w18 * w18.sqrt())) * exp_iv(IV(-16))
    mu0_uhi = CTX_HI.add(CTX_HI.multiply(decimal_sum_ctx(CTX_HI, (pts_mu0[i].hi for i in range(n_bins))), h_w.hi), pts_mu0[-1].hi)
    mu0_ulo = CTX_LO.multiply(decimal_sum_ctx(CTX_LO, (pts_mu0[i + 1].lo for i in range(n_bins))), h_w.lo)
    kap_uhi = CTX_HI.add(CTX_HI.multiply(decimal_sum_ctx(CTX_HI, (pts_gk[i].hi for i in range(n_bins))), h_w.hi), tail_gk.hi)
    mu0_hnum = int(CTX_HI.to_integral_value(CTX_HI.multiply(mu0_uhi, Decimal(10 ** 6))))
    mu0_lnum = int(CTX_LO.to_integral_value(CTX_LO.multiply(mu0_ulo, Decimal(10 ** 6))))
    kap_hnum = int(CTX_HI.to_integral_value(CTX_HI.multiply(kap_uhi, Decimal(10 ** 6))))
    assert mu0_lnum == 422410 and mu0_hnum == 427310 and kap_hnum == 236657
    return mu0_lnum, mu0_hnum, kap_hnum


def certify_theta74_moments():
    alpha = IV.frac(9, 10)
    alpha_d = Decimal('0.9')
    n_bins = 10000
    hw_hi = CTX28_HI.divide(Decimal(22), Decimal(n_bins))
    hw_lo = CTX28_LO.divide(Decimal(22), Decimal(n_bins))
    eh_hi = exp28_up(-CTX28_LO.multiply(alpha_d, hw_lo))
    eh_lo = exp28_dn(-CTX28_HI.multiply(alpha_d, hw_hi))
    ew_hi, ew_lo = Decimal(1), Decimal(1)
    inv_n_lo = CTX28_LO.divide(Decimal(1), Decimal(n_bins))
    inv_n_hi = CTX28_HI.divide(Decimal(1), Decimal(n_bins))
    pts_ew_hi, pts_mu_hi, pts_mu_lo, pts_phi_hi = [], [], [], []
    for i in range(n_bins + 1):
        w_lo = CTX28_LO.add(Decimal(2), CTX28_LO.multiply(Decimal(22 * i), inv_n_lo))
        w_hi = CTX28_HI.add(Decimal(2), CTX28_HI.multiply(Decimal(22 * i), inv_n_hi))
        w1_lo, w1_hi = CTX28_LO.add(w_lo, Decimal(1)), CTX28_HI.add(w_hi, Decimal(1))
        w2_lo, w2_hi = CTX28_LO.add(w_lo, Decimal(2)), CTX28_HI.add(w_hi, Decimal(2))
        w74_lo, w74_hi = pow74_28_dn(w_lo), pow74_28_up(w_hi)
        w1_34_lo = CTX28_LO.multiply(sqrt28_dn(w1_lo), qrt28_dn(w1_lo))
        w1_34_hi = CTX28_HI.multiply(sqrt28_up(w1_hi), qrt28_up(w1_hi))
        w2_34_lo = CTX28_LO.multiply(sqrt28_dn(w2_lo), qrt28_dn(w2_lo))
        r0_lo = qrt28_dn(CTX28_LO.divide(w2_lo, w1_hi))
        r0_hi = qrt28_up(CTX28_HI.divide(w2_hi, w1_lo))
        at_lo, _ = atan28_bounds(r0_lo)
        ln_hi = ln28_up(CTX28_HI.divide(CTX28_HI.add(r0_hi, Decimal(1)), CTX28_LO.subtract(r0_lo, Decimal(1))))
        phi_hi = CTX28_HI.subtract(
            CTX28_HI.multiply(w1_34_hi, CTX28_HI.subtract(ln_hi, CTX28_LO.multiply(Decimal(2), at_lo))),
            CTX28_LO.divide(CTX28_LO.multiply(Decimal(4), w2_34_lo), Decimal(3)),
        )
        ew_div_hi = CTX28_HI.divide(ew_hi, w74_lo)
        ew_div_lo = CTX28_LO.divide(ew_lo, w74_hi)
        pts_ew_hi.append(ew_div_hi)
        pts_mu_hi.append(CTX28_HI.multiply(ew_div_hi, w1_34_hi))
        pts_mu_lo.append(CTX28_LO.multiply(ew_div_lo, w1_34_lo))
        pts_phi_hi.append(phi_hi)
        ew_hi = CTX28_HI.multiply(ew_hi, eh_hi)
        ew_lo = CTX28_LO.multiply(ew_lo, eh_lo)
    w24 = IV(24)
    w24_74 = w24 * w24.sqrt() * w24.qrt()
    q25 = IV(25).qrt()
    w25_34 = q25 * q25 * q25
    em_tail = exp_iv(IV(0) - alpha * IV(22)) / alpha
    tail_mu = (w25_34 / w24_74) * em_tail
    tail_kap = (w25_34 * ln_iv(IV(8 * 26)) / w24_74) * em_tail
    mu_uhi = CTX28_HI.add(CTX28_HI.multiply(decimal_sum_ctx(CTX28_HI, (pts_mu_hi[i] for i in range(n_bins))), hw_hi), tail_mu.hi)
    mu_ulo = CTX28_LO.multiply(decimal_sum_ctx(CTX28_LO, (pts_mu_lo[i + 1] for i in range(n_bins))), hw_lo)
    kap_uhi = CTX28_HI.add(CTX28_HI.multiply(decimal_sum_ctx(CTX28_HI, (CTX28_HI.multiply(pts_ew_hi[i], pts_phi_hi[i + 1]) for i in range(n_bins))), hw_hi), tail_kap.hi)
    mu74_hnum = int(CTX28_HI.to_integral_value(CTX28_HI.multiply(mu_uhi, Decimal(10 ** 6))))
    mu74_lnum = int(CTX28_LO.to_integral_value(CTX28_LO.multiply(mu_ulo, Decimal(10 ** 6))))
    kap74_hnum = int(CTX28_HI.to_integral_value(CTX28_HI.multiply(kap_uhi, Decimal(10 ** 6))))
    assert mu74_lnum == 496765 and mu74_hnum == 498257 and kap74_hnum == 143928
    return mu74_lnum, mu74_hnum, kap74_hnum


def k32_bar_v217_iv(z0_int, sa_iv, sb_iv, mu0_lnum, mu0_hnum, kap_hnum):
    delta_bjs = IV.frac(161, 1000000000)
    ln_z = ln_iv(IV(z0_int))
    ln_z2 = ln_z * ln_z
    ln_286 = ln_iv(IV(286))
    ln_11 = ln_iv(IV(11))
    sqrt2, sqrt3 = IV(2).sqrt(), IV(3).sqrt()
    c32 = IV(3) * sqrt3 / (IV(2) * sqrt2)

    def eta_d(log_y_iv):
        c_iv = IV.frac(1, 2) if log_y_iv.lo >= ln_286.hi else IV(1)
        return c_iv / (log_y_iv * log_y_iv) + delta_bjs

    mu0_hi = IV.frac(mu0_hnum, 1000000)
    mu0_lo = IV.frac(mu0_lnum, 1000000)
    kap_hi = IV.frac(kap_hnum, 1000000)
    exp_sb_m2 = exp_iv(sb_iv - IV(2))
    sa_m1 = sa_iv - IV(1)

    psi_sa = IV(2) * (sa_iv / sa_m1).sqrt() - IV(2) * ln_iv(sa_iv.sqrt() + sa_m1.sqrt())
    psi_sb = IV(2) * (sb_iv / (sb_iv - IV(1))).sqrt() - IV(2) * ln_iv(sb_iv.sqrt() + (sb_iv - IV(1)).sqrt())
    psi_iv = IV(psi_sb.lo, psi_sa.hi)
    if psi_iv.lo >= 0:
        p1 = exp_sb_m2 * (mu0_hi * psi_iv + kap_hi)
    elif psi_iv.hi <= 0:
        p1 = exp_sb_m2 * (mu0_lo * psi_iv + kap_hi)
    else:
        p1 = exp_sb_m2 * (IV(max((mu0_hi * psi_iv).hi, (mu0_lo * psi_iv).hi)) + kap_hi)

    rat_sa = (sa_iv / sa_m1) * (sa_iv / sa_m1).sqrt()
    b_j = eta_d(ln_z) * mu0_hi * exp_sb_m2 * rat_sa

    em1, em3 = exp_iv(IV(-1)), exp_iv(IV(-3))
    c53 = IV(5) * IV(5).sqrt() / (IV(3) * sqrt3)
    c75 = IV(7) * IV(7).sqrt() / (IV(5) * IV(5).sqrt())
    sa2_lz2 = sa_iv * sa_iv * ln_z2
    p2a_int = exp_sb_m2 * (
        IV(2) * sqrt2 * ((IV(5) - IV(6) * em1) / sa2_lz2 + delta_bjs * (IV(1) - em1) / IV(4))
        + c53 * ((IV(6) * em1 - IV(8) * em3) / sa2_lz2 + delta_bjs * (em1 - em3) / IV(5))
        + c75 * em3 * (IV(8) / sa2_lz2 + delta_bjs / IV.frac(31, 4))
    )
    p2a_end = eta_d(IV.frac(1, 4) * sa_iv * ln_z) * exp_sb_m2 * (IV(2) * sqrt2) * (IV(16) / sa2_lz2 + delta_bjs)
    p2a = p2a_int + p2a_end

    if sa_iv.lo >= Decimal(4):
        p2b = IV(0)
    else:
        y_lo, y_hi = IV(1) - IV(1) / sa_iv, IV.frac(3, 4)

        def phi_32(y):
            sy = y.sqrt()
            return ln_iv((IV(1) + sy) / (IV(1) - sy)) - IV(2) / sy

        def phi_72(y):
            sy = y.sqrt()
            y32 = y * sy
            return phi_32(y) - IV.frac(2, 3) / y32 - IV.frac(2, 5) / (y * y32)

        int_y32 = phi_32(y_hi) - phi_32(y_lo)
        y_286 = (IV(3) * ln_286) / (sa_iv * ln_z)
        if y_286.hi <= y_lo.lo:
            int_c_y72 = IV.frac(1, 2) * (phi_72(y_hi) - phi_72(y_lo))
        elif y_286.lo >= y_hi.hi:
            int_c_y72 = phi_72(y_hi) - phi_72(y_lo)
        else:
            y_cut = IV(y_286.hi)
            int_c_y72 = (phi_72(y_cut) - phi_72(y_lo)) + IV.frac(1, 2) * (phi_72(y_hi) - phi_72(y_cut))
        p2b_int = exp_sb_m2 * c32 * (delta_bjs * int_y32 + (IV(9) / sa2_lz2) * int_c_y72)
        lz_max_lo = IV(min(ln_z.lo, (sa_iv * ln_z - IV(3) * ln_11).lo))
        lu2_max_lo = IV(max(((sa_m1 / IV(3)) * ln_z).lo, ln_11.lo))
        p2b_end = eta_d(lz_max_lo) * eta_d(lu2_max_lo) * c32 * exp_sb_m2 * rat_sa
        p2b = p2b_int + p2b_end
    return p1 + b_j + p2a + p2b


def row_excess_iv(q2_int, z0_int, sa_iv, sb_iv, theta_num, theta_den, alpha_num, alpha_den):
    assert z0_int >= 12168 and q2_int <= 23
    delta_bjs = IV.frac(161, 1000000000)
    ln_z = ln_iv(IV(z0_int))
    u2 = ln_iv(IV(q2_int)) / ln_z
    assert u2.hi < Decimal('0.333333')
    theta_iv = IV.frac(theta_num, theta_den)
    alpha_iv = IV.frac(alpha_num, alpha_den)
    ez = IV.frac(1, 2) / (ln_z * ln_z) + delta_bjs
    half = IV.frac(1, 2)
    rem_h = sa_iv - half - u2
    fac_h = pow_iv(sb_iv / rem_h, theta_iv)
    exp_h = exp_iv(alpha_iv * (sb_iv + IV(1) - (sa_iv - half) / u2))
    i_low = ((half - u2) / u2) * fac_h * exp_h
    rem_1 = sa_iv - IV(1) - u2
    fac_1 = pow_iv(sb_iv / rem_1, theta_iv)
    exp_1 = exp_iv(alpha_iv * (sb_iv + IV(1) - (sa_iv - IV(1)) / u2))
    i_high = (IV(2) * u2 / alpha_iv) * fac_1 * exp_1
    b_top = ez * fac_1 * exp_1
    return (i_low + i_high + b_top) / IV(q2_int)


def audit_support_theta32_v217(primes_120k, mu0_lnum, mu0_hnum, kap_hnum):
    k_cap = Decimal('0.200')
    k_cap_iv = IV.frac(1, 5)

    p7_6450 = [p for p in primes_120k if 7 <= p <= 6450]
    ln_p_lo = {p: ln28_dn(Decimal(p)) for p in p7_6450}
    ln_p_hi = {p: ln28_up(Decimal(p)) for p in p7_6450}

    K32_z = {}
    for z in p7_6450:
        if z == 7:
            continue
        if z > 43:
            break
        ops = [p for p in p7_6450 if p < z]
        d_th = []
        for mask in range(1 << len(ops)):
            ch = sorted([ops[i] for i in range(len(ops)) if (mask >> i) & 1], reverse=True)
            dm, pr = 0, 1
            for idx, q in enumerate(ch):
                if (idx + 1) % 2 == 0 and pr * (q ** 3) > dm:
                    dm = pr * (q ** 3)
                pr *= q
            d_th.append(dm)
        d_th.sort()
        iv_lz = ln_iv(IV(z))
        c0 = bisect.bisect_right(d_th, z * z)
        best_hi = (IV(c0) / (IV(z * z) / ((IV(2) * iv_lz) * (IV(2) * iv_lz).sqrt()))).hi
        for dm in d_th:
            if dm > z * z:
                cnt = bisect.bisect_right(d_th, dm)
                s_iv = ln_iv(IV(dm)) / iv_lz
                slz = s_iv * iv_lz
                w_iv = (exp_iv(IV(2) - s_iv) * IV(dm)) / (slz * slz.sqrt())
                ch_hi = (IV(cnt) / w_iv).hi
                if ch_hi > best_hi:
                    best_hi = ch_hi
        K32_z[z] = CTX28_HI.add(best_hi, Decimal('1e-24'))

    assert K32_z[13] < Decimal('0.210')
    assert max(v for p, v in K32_z.items() if p != 13) < k_cap

    rows_by_q2 = {}
    for i2, q2 in enumerate(p7_6450):
        if q2 == 7:
            continue
        l2_lo, l2_hi = ln_p_lo[q2], ln_p_hi[q2]
        two_l2_lo = CTX28_LO.multiply(Decimal(2), l2_lo)
        tl2_lo, tl2_hi = CTX28_LO.multiply(Decimal(3), l2_lo), CTX28_HI.multiply(Decimal(3), l2_hi)
        rlist = []
        for q1 in p7_6450[i2 + 1:]:
            inv_qq = CTX28_HI.divide(Decimal(1), Decimal(q1 * q2))
            er = CTX28_HI.multiply(inv_qq, exp28_up(CTX28_HI.divide(ln_p_hi[q1], l2_lo)))
            rs1 = CTX28_HI.add(CTX28_HI.divide(ln_p_hi[q1], two_l2_lo), Decimal('1.5'))
            rs32 = CTX28_HI.multiply(inv_qq, CTX28_HI.multiply(rs1, sqrt28_up(rs1)))
            rlist.append((q1, rs32, er, CTX28_LO.add(ln_p_lo[q1], tl2_lo), CTX28_HI.add(ln_p_hi[q1], tl2_hi)))
        rows_by_q2[q2] = rlist

    s_bins = [Decimal('2.0'), Decimal('2.18'), Decimal('2.38'), Decimal('2.62'), Decimal('2.90'), Decimal('3.22'), Decimal('3.60'), Decimal('4.0')]
    n_sb = len(s_bins)
    exp_1_plus_sa = [exp28_up(CTX28_HI.add(Decimal(1), sa)) for sa in s_bins]
    exp_sa_m2 = [exp28_up(CTX28_HI.subtract(sa, Decimal(2))) for sa in s_bins]

    def cert_block_32(za, zb):
        logz_lo = ln28_dn(Decimal(za)) if za != zb else ln_p_lo[za]
        logz_hi = ln28_up(Decimal(zb)) if za != zb else ln_p_hi[zb]
        ops = [p for p in p7_6450 if p < zb]
        u2_lo_map = {q2: CTX28_LO.divide(ln_p_lo[q2], logz_hi) for q2 in ops if q2 >= 11}
        u2_hi_map = {q2: CTX28_HI.divide(ln_p_hi[q2], logz_lo) for q2 in ops if q2 >= 11}
        u1_hi_map = {q1: CTX28_HI.divide(ln_p_hi[q1], logz_lo) for q1 in ops}
        pi_lt_zb = bisect.bisect_left(primes_120k, zb)
        base_1 = pi_lt_zb - 2
        tots = []
        for b_idx, sa in enumerate(s_bins):
            if b_idx < n_sb - 1:
                zb_sb = exp28_up(CTX28_HI.multiply(s_bins[b_idx + 1], logz_hi))
                c7 = sum(1 for q1 in ops if q1 > 7 and Decimal(343 * q1) < zb_sb)
            else:
                c7 = max(0, pi_lt_zb - 4)
            arg_lo = CTX28_LO.subtract(CTX28_LO.multiply(sa, logz_lo), CTX28_HI.subtract(sa, Decimal(2)))
            slnz_hi = CTX28_HI.multiply(sa, logz_hi)
            w_sa_lo = CTX28_LO.divide(exp28_dn(arg_lo), CTX28_HI.multiply(slnz_hi, sqrt28_up(slnz_hi)))
            tots.append(CTX28_HI.divide(Decimal(base_1 + c7), w_sa_lo))
        for q2 in ops:
            if q2 == 7:
                continue
            u2_lo, u2_hi = u2_lo_map[q2], u2_hi_map[q2]
            kq2 = K32_z.get(q2, k_cap)
            two_u2 = CTX28_LO.multiply(Decimal(2), u2_lo)
            eneg = [CTX28_HI.multiply(exp_1_plus_sa[b_idx], exp28_up(CTX28_LO.divide(s_bins[b_idx], u2_hi).copy_negate())) for b_idx in range(n_sb)]
            fac_floor_exp = []
            for b_idx in range(n_sb):
                f_fl = CTX28_HI.divide(s_bins[b_idx], two_u2)
                fac_floor_exp.append(CTX28_HI.multiply(CTX28_HI.multiply(f_fl, sqrt28_up(f_fl)), exp_sa_m2[b_idx]))
            for q1, rs32, er, lplo, lphi in rows_by_q2[q2]:
                if q1 >= zb:
                    break
                u1_hi = u1_hi_map[q1]
                sj_lo = CTX28_LO.divide(lplo, logz_hi)
                sj_hi = CTX28_HI.divide(lphi, logz_lo)
                cw_sj_hi = None
                ker = CTX28_HI.multiply(kq2, er)
                inv_k = CTX28_HI.divide(kq2, Decimal(q1 * q2))
                for b_idx in range(n_sb - 1):
                    sa, sb = s_bins[b_idx], s_bins[b_idx + 1]
                    if sj_lo >= sb:
                        continue
                    if sa <= sj_lo:
                        if cw_sj_hi is None:
                            cw_sj_hi = CTX28_HI.multiply(kq2, CTX28_HI.multiply(rs32, exp28_up(CTX28_HI.subtract(sj_hi, Decimal(2)))))
                        tots[b_idx] = CTX28_HI.add(tots[b_idx], cw_sj_hi)
                    else:
                        rem_b = CTX28_LO.subtract(CTX28_LO.subtract(sa, u1_hi), u2_hi)
                        if rem_b <= two_u2:
                            tots[b_idx] = CTX28_HI.add(tots[b_idx], CTX28_HI.multiply(inv_k, fac_floor_exp[b_idx]))
                        else:
                            fac1 = CTX28_HI.divide(sa, rem_b)
                            fac32 = CTX28_HI.multiply(fac1, sqrt28_up(fac1))
                            tots[b_idx] = CTX28_HI.add(tots[b_idx], CTX28_HI.multiply(ker, CTX28_HI.multiply(eneg[b_idx], fac32)))
                rem_4 = CTX28_LO.subtract(CTX28_LO.subtract(Decimal(4), u1_hi), u2_hi)
                if rem_4 <= two_u2:
                    tots[-1] = CTX28_HI.add(tots[-1], CTX28_HI.multiply(inv_k, fac_floor_exp[-1]))
                else:
                    fac4 = CTX28_HI.divide(Decimal(4), rem_4)
                    fac4_32 = CTX28_HI.multiply(fac4, sqrt28_up(fac4))
                    tots[-1] = CTX28_HI.add(tots[-1], CTX28_HI.multiply(ker, CTX28_HI.multiply(eneg[-1], fac4_32)))
        return max(tots)

    for z in p7_6450:
        if 47 <= z <= 241:
            K32_z[z] = cert_block_32(z, z)
    max_prime_47_241 = max(K32_z[p] for p in K32_z if 47 <= p <= 241)
    assert max_prime_47_241 < k_cap

    blocks_241_6450 = [241]
    while blocks_241_6450[-1] < 6450:
        blocks_241_6450.append(min(6450, (blocks_241_6450[-1] * 11) // 10 + 2))
    max_disc_blk = Decimal(0)
    for i in range(len(blocks_241_6450) - 1):
        za, zb = blocks_241_6450[i], blocks_241_6450[i + 1]
        bh = cert_block_32(za, zb)
        for p in p7_6450:
            if za < p <= zb:
                K32_z[p] = bh
        if bh > max_disc_blk:
            max_disc_blk = bh
        assert bh < k_cap, f'Discrete theta=3/2 block [{za}, {zb}] exceeded 0.200: {bh}'

    # Bounded RS62 positivity windows [6450, 8400], [8400, 10600], [10600, 13001] (only p=13 exceeds 1/5!):
    ln11_lo, ln11_hi = ln28_dn(Decimal(11)), ln28_up(Decimal(11))
    ln286_hi = ln28_up(Decimal(286))
    sq2_hi, sq2_lo = sqrt28_up(Decimal(2)), sqrt28_dn(Decimal(2))
    c32_hi = CTX28_HI.divide(CTX28_HI.multiply(Decimal(3), sqrt28_up(Decimal(3))), CTX28_LO.multiply(Decimal(2), sq2_lo))
    em1_lo, em1_hi = exp28_dn(Decimal(-1)), exp28_up(Decimal(-1))
    em3_lo, em3_hi = exp28_dn(Decimal(-3)), exp28_up(Decimal(-3))
    c53_hi = CTX28_HI.divide(CTX28_HI.multiply(Decimal(5), sqrt28_up(Decimal(5))), CTX28_LO.multiply(Decimal(3), sqrt28_dn(Decimal(3))))
    c75_hi = CTX28_HI.divide(CTX28_HI.multiply(Decimal(7), sqrt28_up(Decimal(7))), CTX28_LO.multiply(Decimal(5), sqrt28_dn(Decimal(5))))

    def ph72_up(y):
        sy_hi = sqrt28_up(y)
        y32_hi = CTX28_HI.multiply(y, sy_hi)
        y52_hi = CTX28_HI.multiply(y, y32_hi)
        p32 = CTX28_HI.subtract(ln28_up(CTX28_HI.divide(CTX28_HI.add(Decimal(1), sy_hi), CTX28_LO.subtract(Decimal(1), sy_hi))), CTX28_LO.divide(Decimal(2), sy_hi))
        return CTX28_HI.subtract(p32, CTX28_LO.add(CTX28_LO.divide(Decimal(2), CTX28_HI.multiply(Decimal(3), y32_hi)), CTX28_LO.divide(Decimal(2), CTX28_HI.multiply(Decimal(5), y52_hi))))

    def ph72_dn(y):
        sy_lo, sy_hi = sqrt28_dn(y), sqrt28_up(y)
        y32_lo = CTX28_LO.multiply(y, sy_lo)
        y52_lo = CTX28_LO.multiply(y, y32_lo)
        p32 = CTX28_LO.subtract(ln28_dn(CTX28_LO.divide(CTX28_LO.add(Decimal(1), sy_lo), CTX28_HI.subtract(Decimal(1), sy_hi))), CTX28_HI.divide(Decimal(2), sy_lo))
        return CTX28_LO.subtract(p32, CTX28_HI.add(CTX28_HI.divide(Decimal(2), CTX28_LO.multiply(Decimal(3), y32_lo)), CTX28_HI.divide(Decimal(2), CTX28_LO.multiply(Decimal(5), y52_lo))))

    p_le13001 = [p for p in primes_120k if 17 <= p <= 13001]
    ln_13k_lo = {p: ln28_dn(Decimal(p)) for p in p_le13001}
    ln_13k_hi = {p: ln28_up(Decimal(p)) for p in p_le13001}
    l13_lo, l13_hi = ln28_dn(Decimal(13)), ln28_up(Decimal(13))
    diff13 = CTX28_HI.subtract(K32_z[13], k_cap)

    def exc13_win(za_int, zb_int, sa, sb):
        lza_lo, lzb_hi = ln28_dn(Decimal(za_int)), ln28_up(Decimal(zb_int))
        esb2 = exp28_up(CTX28_HI.subtract(sb, Decimal(2)))
        slzb_hi = CTX28_HI.multiply(sb, lzb_hi)
        tl2_lo, tl2_hi = CTX28_LO.multiply(Decimal(3), l13_lo), CTX28_HI.multiply(Decimal(3), l13_hi)
        two_l2_lo = CTX28_LO.multiply(Decimal(2), l13_lo)
        tot_e = Decimal(0)
        for q1 in p_le13001:
            if q1 >= zb_int:
                break
            l1_lo, l1_hi = ln_13k_lo[q1], ln_13k_hi[q1]
            if CTX28_LO.add(l1_lo, tl2_lo) >= slzb_hi:
                break
            lact_hi = CTX28_HI.divide(CTX28_HI.add(l1_hi, tl2_hi), sa)
            if lza_lo >= l1_hi and lza_lo >= lact_hi:
                u1_hi = CTX28_HI.divide(l1_hi, lza_lo)
                u2_hi = CTX28_HI.divide(l13_hi, lza_lo)
                rem_lo = CTX28_LO.subtract(CTX28_LO.subtract(sa, u1_hi), u2_hi)
                rat1 = CTX28_HI.divide(sb, rem_lo)
                wh = CTX28_HI.multiply(CTX28_HI.multiply(rat1, sqrt28_up(rat1)), exp28_up(CTX28_HI.subtract(sb, CTX28_LO.divide(rem_lo, u2_hi))))
            else:
                rat1 = CTX28_HI.divide(CTX28_HI.add(l1_hi, tl2_hi), two_l2_lo)
                wh = CTX28_HI.multiply(CTX28_HI.multiply(rat1, sqrt28_up(rat1)), esb2)
            tot_e = CTX28_HI.add(tot_e, CTX28_HI.multiply(CTX28_HI.divide(diff13, Decimal(13 * q1)), wh))
        return tot_e

    def k32_cap28_le1e8_v217(za_int, zb_int, sa, sb):
        lz_lo, lz_hi = ln28_dn(Decimal(za_int)), ln28_up(Decimal(zb_int))
        lz_lo2 = CTX28_LO.multiply(lz_lo, lz_lo)
        u_min = CTX28_LO.divide(ln11_lo, lz_hi)
        esb2 = exp28_up(CTX28_HI.subtract(sb, Decimal(2)))
        sa_m1 = CTX28_LO.subtract(sa, Decimal(1))
        r_s = sqrt28_up(CTX28_HI.divide(sa, sa_m1))
        psi_hi = CTX28_HI.subtract(CTX28_HI.multiply(Decimal(2), r_s), CTX28_LO.multiply(Decimal(2), ln28_dn(CTX28_LO.add(sqrt28_dn(sa), sqrt28_dn(sa_m1)))))
        mu_f = Decimal(mu0_hnum) / Decimal(10 ** 6) if psi_hi >= 0 else Decimal(mu0_lnum) / Decimal(10 ** 6)
        p1_hi = CTX28_HI.multiply(esb2, CTX28_HI.add(CTX28_HI.multiply(mu_f, psi_hi), Decimal(kap_hnum) / Decimal(10 ** 6)))
        rat1 = CTX28_HI.divide(sa, sa_m1)
        rat_sa = CTX28_HI.multiply(rat1, sqrt28_up(rat1))
        bj_hi = CTX28_HI.multiply(CTX28_HI.divide(Decimal('0.5'), lz_lo2), CTX28_HI.multiply(Decimal(mu0_hnum) / Decimal(10 ** 6), CTX28_HI.multiply(esb2, rat_sa)))
        sa2_lz2 = CTX28_LO.multiply(CTX28_LO.multiply(sa, sa), lz_lo2)
        p2a_int = CTX28_HI.multiply(esb2, CTX28_HI.divide(
            CTX28_HI.add(
                CTX28_HI.multiply(CTX28_HI.multiply(Decimal(2), sq2_hi), CTX28_HI.subtract(Decimal(5), CTX28_LO.multiply(Decimal(6), em1_lo))),
                CTX28_HI.add(
                    CTX28_HI.multiply(c53_hi, CTX28_HI.subtract(CTX28_HI.multiply(Decimal(6), em1_hi), CTX28_LO.multiply(Decimal(8), em3_lo))),
                    CTX28_HI.multiply(Decimal(8), CTX28_HI.multiply(c75_hi, em3_hi)),
                ),
            ), sa2_lz2))
        l_q4 = CTX28_LO.multiply(CTX28_LO.multiply(Decimal('0.25'), sa), lz_lo)
        err_q4 = CTX28_HI.divide(Decimal('0.5') if l_q4 >= ln286_hi else Decimal(1), CTX28_LO.multiply(l_q4, l_q4))
        p2a_hi = CTX28_HI.add(p2a_int, CTX28_HI.multiply(err_q4, CTX28_HI.multiply(esb2, CTX28_HI.multiply(CTX28_HI.multiply(Decimal(2), sq2_hi), CTX28_HI.divide(Decimal(16), sa2_lz2)))))
        ylo = max(CTX28_LO.subtract(Decimal(1), CTX28_HI.divide(Decimal(1), sa)), CTX28_LO.divide(CTX28_LO.multiply(Decimal(3), u_min), sb))
        yhi = Decimal('0.75')
        p2b_hi = Decimal(0)
        if ylo < yhi:
            y286 = CTX28_HI.divide(CTX28_HI.multiply(Decimal(3), ln286_hi), CTX28_LO.multiply(sa, lz_lo))
            if y286 <= ylo:
                icy72 = CTX28_HI.multiply(Decimal('0.5'), CTX28_HI.subtract(ph72_up(yhi), ph72_dn(ylo)))
            elif y286 >= yhi:
                icy72 = CTX28_HI.subtract(ph72_up(yhi), ph72_dn(ylo))
            else:
                icy72 = CTX28_HI.add(CTX28_HI.subtract(ph72_up(y286), ph72_dn(ylo)), CTX28_HI.multiply(Decimal('0.5'), CTX28_HI.subtract(ph72_up(yhi), ph72_dn(y286))))
            p2b_int = CTX28_HI.multiply(CTX28_HI.multiply(esb2, c32_hi), CTX28_HI.multiply(CTX28_HI.divide(Decimal(9), sa2_lz2), icy72))
            lz_max_lo = min(lz_lo, CTX28_LO.subtract(CTX28_LO.multiply(sa, lz_lo), CTX28_HI.multiply(Decimal(3), ln11_hi)))
            lu2_max_lo = max(CTX28_LO.multiply(CTX28_LO.divide(sa_m1, Decimal(3)), lz_lo), ln11_lo)
            e_zm = CTX28_HI.divide(Decimal('0.5') if lz_max_lo >= ln286_hi else Decimal(1), CTX28_LO.multiply(lz_max_lo, lz_max_lo))
            e_u2m = CTX28_HI.divide(Decimal('0.5') if lu2_max_lo >= ln286_hi else Decimal(1), CTX28_LO.multiply(lu2_max_lo, lu2_max_lo))
            p2b_hi = CTX28_HI.add(p2b_int, CTX28_HI.multiply(CTX28_HI.multiply(e_zm, e_u2m), CTX28_HI.multiply(c32_hi, CTX28_HI.multiply(esb2, rat_sa))))
        return CTX28_HI.add(p1_hi, CTX28_HI.add(bj_hi, CTX28_HI.add(p2a_hi, p2b_hi)))

    s_cells = [Decimal(2) + Decimal(m) / Decimal(200) for m in range(100)] + [Decimal('2.5') + Decimal(15 * m) / Decimal(1000) for m in range(101)]
    rs_win_report = {}
    for za, zb in [(6450, 8400), (8400, 10600), (10600, 13001)]:
        inhom = CTX28_HI.divide(CTX28_HI.multiply(Decimal('7.0997'), sqrt28_up(ln28_up(Decimal(za)))), Decimal(za))
        clos = Decimal(0)
        for i in range(len(s_cells) - 1):
            sa, sb = s_cells[i], s_cells[i + 1]
            c_cell = CTX28_HI.add(inhom, CTX28_HI.add(CTX28_HI.multiply(k_cap, k32_cap28_le1e8_v217(za, zb, sa, sb)), exc13_win(za, zb, sa, sb)))
            if c_cell > clos:
                clos = c_cell
        assert clos < k_cap, f'RS62-positivity window [{za}, {zb}] exceeded 0.200: {clos}'
        rs_win_report[f'[{za}, {zb}]'] = str(CTX_HI.quantize(clos, Decimal('1e-8')))

    s_grid_iv = [IV(2) + IV.frac(m, 400) for m in range(80)] + [IV.frac(22, 10) + IV.frac(9 * m, 1000) for m in range(200)]
    inhom_13001 = (IV.frac(70997, 10000) * ln_iv(IV(13001)).sqrt()) / IV(13001)
    diff13_iv = IV(diff13)
    clos_13001 = Decimal(0)
    sup_kb_13001 = Decimal(0)
    for i in range(len(s_grid_iv)):
        sa = s_grid_iv[i]
        sb = IV(4) if i == len(s_grid_iv) - 1 else s_grid_iv[i + 1]
        if sb.hi > Decimal(4):
            sb = IV(4)
        kb = k32_bar_v217_iv(13001, sa, sb, mu0_lnum, mu0_hnum, kap_hnum)
        if kb.hi > sup_kb_13001:
            sup_kb_13001 = kb.hi
        tot_iv = inhom_13001 + k_cap_iv * kb + diff13_iv * row_excess_iv(13, 13001, sa, sb, 3, 2, 1, 1)
        if tot_iv.hi > clos_13001:
            clos_13001 = tot_iv.hi
    assert clos_13001 < k_cap, f'[13001, inf) closure exceeded 0.200: {clos_13001}'

    # V2.40 five-prime exception refinement E_{3/2} = {11, 13, 17, 19, 23}:
    # Certifies K_{3/2}^{(7),sharp} = 17/100 = 0.170 across ALL primes p >= 29 and ALL real z >= 241!
    k_sharp = Decimal('0.170')
    k_sharp_iv = IV.frac(17, 100)
    exc5_primes = [11, 13, 17, 19, 23]
    assert max(K32_z[p] for p in K32_z if 29 <= p <= 43) < k_sharp
    p7_8400 = [p for p in primes_120k if 7 <= p <= 8400]
    ln_p8_lo = {p: ln28_dn(Decimal(p)) for p in p7_8400}
    ln_p8_hi = {p: ln28_up(Decimal(p)) for p in p7_8400}
    rows_by_q2_8400 = {}
    for i2, q2 in enumerate(p7_8400):
        if q2 == 7:
            continue
        l2_lo, l2_hi = ln_p8_lo[q2], ln_p8_hi[q2]
        two_l2_lo = CTX28_LO.multiply(Decimal(2), l2_lo)
        tl2_lo, tl2_hi = CTX28_LO.multiply(Decimal(3), l2_lo), CTX28_HI.multiply(Decimal(3), l2_hi)
        rlist8 = []
        for q1 in p7_8400[i2 + 1:]:
            inv_qq = CTX28_HI.divide(Decimal(1), Decimal(q1 * q2))
            er = CTX28_HI.multiply(inv_qq, exp28_up(CTX28_HI.divide(ln_p8_hi[q1], l2_lo)))
            rs1 = CTX28_HI.add(CTX28_HI.divide(ln_p8_hi[q1], two_l2_lo), Decimal('1.5'))
            rs32 = CTX28_HI.multiply(inv_qq, CTX28_HI.multiply(rs1, sqrt28_up(rs1)))
            rlist8.append((q1, rs32, er, CTX28_LO.add(ln_p8_lo[q1], tl2_lo), CTX28_HI.add(ln_p8_hi[q1], tl2_hi)))
        rows_by_q2_8400[q2] = rlist8

    K32_sharp_z = {p: K32_z[p] for p in K32_z if p <= 241}
    assert max(K32_sharp_z[p] for p in K32_sharp_z if 47 <= p <= 241) < k_sharp

    def cert_block_32_sharp(za, zb):
        logz_lo = ln28_dn(Decimal(za)) if za != zb else ln_p8_lo[za]
        logz_hi = ln28_up(Decimal(zb)) if za != zb else ln_p8_hi[zb]
        ops = [p for p in p7_8400 if p < zb]
        u2_lo_map = {q2: CTX28_LO.divide(ln_p8_lo[q2], logz_hi) for q2 in ops if q2 >= 11}
        u2_hi_map = {q2: CTX28_HI.divide(ln_p8_hi[q2], logz_lo) for q2 in ops if q2 >= 11}
        u1_hi_map = {q1: CTX28_HI.divide(ln_p8_hi[q1], logz_lo) for q1 in ops}
        pi_lt_zb = bisect.bisect_left(primes_120k, zb)
        base_1 = pi_lt_zb - 2
        tots = []
        for b_idx, sa in enumerate(s_bins):
            if b_idx < n_sb - 1:
                zb_sb = exp28_up(CTX28_HI.multiply(s_bins[b_idx + 1], logz_hi))
                c7 = sum(1 for q1 in ops if q1 > 7 and Decimal(343 * q1) < zb_sb)
            else:
                c7 = max(0, pi_lt_zb - 4)
            arg_lo = CTX28_LO.subtract(CTX28_LO.multiply(sa, logz_lo), CTX28_HI.subtract(sa, Decimal(2)))
            slnz_hi = CTX28_HI.multiply(sa, logz_hi)
            w_sa_lo = CTX28_LO.divide(exp28_dn(arg_lo), CTX28_HI.multiply(slnz_hi, sqrt28_up(slnz_hi)))
            tots.append(CTX28_HI.divide(Decimal(base_1 + c7), w_sa_lo))
        for q2 in ops:
            if q2 == 7:
                continue
            u2_lo, u2_hi = u2_lo_map[q2], u2_hi_map[q2]
            kq2 = K32_sharp_z.get(q2, k_sharp)
            two_u2 = CTX28_LO.multiply(Decimal(2), u2_lo)
            eneg = [CTX28_HI.multiply(exp_1_plus_sa[b_idx], exp28_up(CTX28_LO.divide(s_bins[b_idx], u2_hi).copy_negate())) for b_idx in range(n_sb)]
            fac_floor_exp = []
            for b_idx in range(n_sb):
                f_fl = CTX28_HI.divide(s_bins[b_idx], two_u2)
                fac_floor_exp.append(CTX28_HI.multiply(CTX28_HI.multiply(f_fl, sqrt28_up(f_fl)), exp_sa_m2[b_idx]))
            for q1, rs32, er, lplo, lphi in rows_by_q2_8400[q2]:
                if q1 >= zb:
                    break
                u1_hi = u1_hi_map[q1]
                sj_lo = CTX28_LO.divide(lplo, logz_hi)
                sj_hi = CTX28_HI.divide(lphi, logz_lo)
                cw_sj_hi = None
                ker = CTX28_HI.multiply(kq2, er)
                inv_k = CTX28_HI.divide(kq2, Decimal(q1 * q2))
                for b_idx in range(n_sb - 1):
                    sa, sb = s_bins[b_idx], s_bins[b_idx + 1]
                    if sj_lo >= sb:
                        continue
                    if sa <= sj_lo:
                        if cw_sj_hi is None:
                            cw_sj_hi = CTX28_HI.multiply(kq2, CTX28_HI.multiply(rs32, exp28_up(CTX28_HI.subtract(sj_hi, Decimal(2)))))
                        tots[b_idx] = CTX28_HI.add(tots[b_idx], cw_sj_hi)
                    else:
                        rem_b = CTX28_LO.subtract(CTX28_LO.subtract(sa, u1_hi), u2_hi)
                        if rem_b <= two_u2:
                            tots[b_idx] = CTX28_HI.add(tots[b_idx], CTX28_HI.multiply(inv_k, fac_floor_exp[b_idx]))
                        else:
                            fac1 = CTX28_HI.divide(sa, rem_b)
                            fac32 = CTX28_HI.multiply(fac1, sqrt28_up(fac1))
                            tots[b_idx] = CTX28_HI.add(tots[b_idx], CTX28_HI.multiply(ker, CTX28_HI.multiply(eneg[b_idx], fac32)))
                rem_4 = CTX28_LO.subtract(CTX28_LO.subtract(Decimal(4), u1_hi), u2_hi)
                if rem_4 <= two_u2:
                    tots[-1] = CTX28_HI.add(tots[-1], CTX28_HI.multiply(inv_k, fac_floor_exp[-1]))
                else:
                    fac4 = CTX28_HI.divide(Decimal(4), rem_4)
                    fac4_32 = CTX28_HI.multiply(fac4, sqrt28_up(fac4))
                    tots[-1] = CTX28_HI.add(tots[-1], CTX28_HI.multiply(ker, CTX28_HI.multiply(eneg[-1], fac4_32)))
        return max(tots)

    blocks_241_8400 = [241]
    while blocks_241_8400[-1] < 8400:
        blocks_241_8400.append(min(8400, (blocks_241_8400[-1] * 11) // 10 + 2))
    max_disc_blk_8400 = Decimal(0)
    for i in range(len(blocks_241_8400) - 1):
        za, zb = blocks_241_8400[i], blocks_241_8400[i + 1]
        bh = cert_block_32_sharp(za, zb)
        for p in p7_8400:
            if za < p <= zb:
                K32_sharp_z[p] = bh
        if bh > max_disc_blk_8400:
            max_disc_blk_8400 = bh
        assert bh < k_sharp, f'Sharp discrete block [{za}, {zb}] exceeded 0.170: {bh}'

    p_all_le13001 = [p for p in primes_120k if 11 <= p <= 13001]
    ln_all13k_lo = {p: ln28_dn(Decimal(p)) for p in p_all_le13001}
    ln_all13k_hi = {p: ln28_up(Decimal(p)) for p in p_all_le13001}

    def exc5_win(za_int, zb_int, sa, sb):
        lza_lo, lzb_hi = ln28_dn(Decimal(za_int)), ln28_up(Decimal(zb_int))
        esb2 = exp28_up(CTX28_HI.subtract(sb, Decimal(2)))
        slzb_hi = CTX28_HI.multiply(sb, lzb_hi)
        tot_all = Decimal(0)
        for qp in exc5_primes:
            diff_q = CTX28_HI.subtract(K32_z[qp], k_sharp)
            lq_lo, lq_hi = ln_all13k_lo[qp], ln_all13k_hi[qp]
            tl2_lo, tl2_hi = CTX28_LO.multiply(Decimal(3), lq_lo), CTX28_HI.multiply(Decimal(3), lq_hi)
            two_l2_lo = CTX28_LO.multiply(Decimal(2), lq_lo)
            for q1 in p_all_le13001:
                if q1 <= qp:
                    continue
                if q1 >= zb_int:
                    break
                l1_lo, l1_hi = ln_all13k_lo[q1], ln_all13k_hi[q1]
                if CTX28_LO.add(l1_lo, tl2_lo) >= slzb_hi:
                    break
                lact_hi = CTX28_HI.divide(CTX28_HI.add(l1_hi, tl2_hi), sa)
                if lza_lo >= l1_hi and lza_lo >= lact_hi:
                    u1_hi = CTX28_HI.divide(l1_hi, lza_lo)
                    u2_hi = CTX28_HI.divide(lq_hi, lza_lo)
                    rem_lo = CTX28_LO.subtract(CTX28_LO.subtract(sa, u1_hi), u2_hi)
                    rat1 = CTX28_HI.divide(sb, rem_lo)
                    wh = CTX28_HI.multiply(CTX28_HI.multiply(rat1, sqrt28_up(rat1)), exp28_up(CTX28_HI.subtract(sb, CTX28_LO.divide(rem_lo, u2_hi))))
                else:
                    rat1 = CTX28_HI.divide(CTX28_HI.add(l1_hi, tl2_hi), two_l2_lo)
                    wh = CTX28_HI.multiply(CTX28_HI.multiply(rat1, sqrt28_up(rat1)), esb2)
                tot_all = CTX28_HI.add(tot_all, CTX28_HI.multiply(CTX28_HI.divide(diff_q, Decimal(qp * q1)), wh))
        return tot_all

    rs_sharp_report = {}
    for za, zb in [(8400, 10600), (10600, 13001)]:
        inhom_s = CTX28_HI.divide(CTX28_HI.multiply(Decimal('7.0997'), sqrt28_up(ln28_up(Decimal(za)))), Decimal(za))
        clos_s = Decimal(0)
        for i in range(len(s_cells) - 1):
            sa, sb = s_cells[i], s_cells[i + 1]
            c_cell = CTX28_HI.add(inhom_s, CTX28_HI.add(CTX28_HI.multiply(k_sharp, k32_cap28_le1e8_v217(za, zb, sa, sb)), exc5_win(za, zb, sa, sb)))
            if c_cell > clos_s:
                clos_s = c_cell
        assert clos_s < k_sharp, f'Sharp RS62 window [{za}, {zb}] exceeded 0.170: {clos_s}'
        rs_sharp_report[f'[{za}, {zb}]'] = str(CTX_HI.quantize(clos_s, Decimal('1e-8')))

    clos_sharp_13001 = Decimal(0)
    for i in range(len(s_grid_iv)):
        sa = s_grid_iv[i]
        sb = IV(4) if i == len(s_grid_iv) - 1 else s_grid_iv[i + 1]
        if sb.hi > Decimal(4):
            sb = IV(4)
        kb = k32_bar_v217_iv(13001, sa, sb, mu0_lnum, mu0_hnum, kap_hnum)
        tot_s = inhom_13001 + k_sharp_iv * kb
        for qp in exc5_primes:
            dq_iv = IV(CTX28_HI.subtract(K32_z[qp], k_sharp))
            tot_s = tot_s + dq_iv * row_excess_iv(qp, 13001, sa, sb, 3, 2, 1, 1)
        if tot_s.hi > clos_sharp_13001:
            clos_sharp_13001 = tot_s.hi
    assert clos_sharp_13001 < k_sharp, f'Sharp [13001, inf) closure exceeded 0.170: {clos_sharp_13001}'

    report = {
        'K_32_at_13_cap': '21/100 (0.210)',
        'K_32_all_other_primes_and_real_ge_241_cap': '1/5 (0.200)',
        'K_32_sharp_p_ge_29_and_real_ge_241_cap': '17/100 (0.170)',
        'five_prime_exception_set_le_23': {str(qp): str(CTX_HI.quantize(K32_z[qp], Decimal('1e-8'))) for qp in exc5_primes},
        'mu0_certified_rational_bracket': f'[{mu0_lnum}/10^6, {mu0_hnum}/10^6]',
        'kappa0_certified_rational_upper': f'{kap_hnum}/10^6',
        'K32_at_13_exact': str(CTX_HI.quantize(K32_z[13], Decimal('1e-8'))),
        'K32_at_11_exact': str(CTX_HI.quantize(K32_z[11], Decimal('1e-8'))),
        'max_prime_11_to_43_excl_13': str(CTX_HI.quantize(max(K32_z[p] for p in K32_z if 11 <= p <= 43 and p != 13), Decimal('1e-8'))),
        'max_prime_29_to_43': str(CTX_HI.quantize(max(K32_z[p] for p in K32_z if 29 <= p <= 43), Decimal('1e-8'))),
        'max_prime_47_to_241': str(CTX_HI.quantize(max_prime_47_241, Decimal('1e-8'))),
        'max_discrete_block_241_to_6450': str(CTX_HI.quantize(max_disc_blk, Decimal('1e-8'))),
        'max_sharp_discrete_block_241_to_8400': str(CTX_HI.quantize(max_disc_blk_8400, Decimal('1e-8'))),
        'rs62_positivity_windows_6450_to_13001': rs_win_report,
        'sharp_rs62_positivity_windows_8400_to_13001': rs_sharp_report,
        'sup_K32_bar_v217_at_13001': str(CTX_HI.quantize(sup_kb_13001, Decimal('1e-8'))),
        'closure_at_13001_inf': str(CTX_HI.quantize(clos_13001, Decimal('1e-8'))),
        'sharp_closure_at_13001_inf': str(CTX_HI.quantize(clos_sharp_13001, Decimal('1e-8'))),
    }
    return report, K32_sharp_z


def k74_bar_iv(z0_int, sa_iv, sb_iv, mu74_lnum, mu74_hnum, kap74_hnum):
    alpha = IV.frac(9, 10)
    delta_bjs = IV.frac(161, 1000000000)
    ln_z = ln_iv(IV(z0_int))
    ln_z2 = ln_z * ln_z
    ln_286 = ln_iv(IV(286))
    ln_11 = ln_iv(IV(11))
    two74 = IV(2) * IV(2).sqrt() * IV(2).qrt()
    f32 = IV.frac(3, 2)
    c74 = f32 * f32.sqrt() * f32.qrt()
    f53 = IV.frac(5, 3)
    c53_74 = f53 * f53.sqrt() * f53.qrt()
    f75 = IV.frac(7, 5)
    c75_74 = f75 * f75.sqrt() * f75.qrt()

    def eta_d(log_y_iv):
        c_iv = IV.frac(1, 2) if log_y_iv.lo >= ln_286.hi else IV(1)
        return c_iv / (log_y_iv * log_y_iv) + delta_bjs

    mu_hi = IV.frac(mu74_hnum, 1000000)
    mu_lo = IV.frac(mu74_lnum, 1000000)
    kap_hi = IV.frac(kap74_hnum, 1000000)
    exp_sb = exp_iv(alpha * (sb_iv - IV(2)))
    sa_m1 = sa_iv - IV(1)

    r_sa = (sa_iv / sa_m1).qrt()
    r_sb = (sb_iv / (sb_iv - IV(1))).qrt()

    def psi_fn(r):
        return IV.frac(4, 3) * r * r * r + ln_iv((r - IV(1)) / (r + IV(1))) + IV(2) * atan_iv(r)

    psi_iv = IV(psi_fn(r_sb).lo, psi_fn(r_sa).hi)
    if psi_iv.lo >= 0:
        p1 = exp_sb * (mu_hi * psi_iv + kap_hi)
    elif psi_iv.hi <= 0:
        p1 = exp_sb * (mu_lo * psi_iv + kap_hi)
    else:
        p1 = exp_sb * (IV(max((mu_hi * psi_iv).hi, (mu_lo * psi_iv).hi)) + kap_hi)

    rat_sa_74 = (sa_iv / sa_m1) * (sa_iv / sa_m1).sqrt() * r_sa
    b_j = eta_d(ln_z) * mu_hi * exp_sb * rat_sa_74

    def int_t_exp_iv(a_int, b_int=None):
        ea = (IV(a_int) / alpha + IV(1) / (alpha * alpha)) * exp_iv(IV(0) - alpha * IV(a_int - 4))
        if b_int is None:
            return ea
        eb = (IV(b_int) / alpha + IV(1) / (alpha * alpha)) * exp_iv(IV(0) - alpha * IV(b_int - 4))
        return ea - eb

    def int_invt_exp_iv(a_int, b_int=None):
        ea = exp_iv(IV(0) - alpha * IV(a_int - 4))
        eb = IV(0) if b_int is None else exp_iv(IV(0) - alpha * IV(b_int - 4))
        return (ea - eb) / (IV(a_int) * alpha)

    sa2_lz2 = sa_iv * sa_iv * ln_z2
    p2a_int = exp_sb * (
        two74 * (int_t_exp_iv(4, 5) / sa2_lz2 + delta_bjs * int_invt_exp_iv(4, 5))
        + c53_74 * (int_t_exp_iv(5, 7) / sa2_lz2 + delta_bjs * int_invt_exp_iv(5, 7))
        + c75_74 * (int_t_exp_iv(7, None) / sa2_lz2 + delta_bjs * int_invt_exp_iv(7, None))
    )
    p2a_end = eta_d(IV.frac(1, 4) * sa_iv * ln_z) * exp_sb * two74 * (IV(16) / sa2_lz2 + delta_bjs)
    p2a = p2a_int + p2a_end

    if sa_iv.lo >= Decimal(4):
        p2b = IV(0)
    else:
        y_lo, y_hi = IV(1) - IV(1) / sa_iv, IV.frac(3, 4)

        def psi74_y(y):
            r = y.qrt()
            return ln_iv((IV(1) + r) / (IV(1) - r)) + IV(2) * atan_iv(r) - IV.frac(4, 3) / (r * r * r)

        def psi154_y(y):
            r = y.qrt()
            y74 = y * y.sqrt() * r
            return psi74_y(y) - IV.frac(4, 7) / y74 - IV.frac(4, 11) / (y * y74)

        int_y74 = psi74_y(y_hi) - psi74_y(y_lo)
        y_286 = (IV(3) * ln_286) / (sa_iv * ln_z)
        if y_286.hi <= y_lo.lo:
            int_c_y154 = IV.frac(1, 2) * (psi154_y(y_hi) - psi154_y(y_lo))
        elif y_286.lo >= y_hi.hi:
            int_c_y154 = psi154_y(y_hi) - psi154_y(y_lo)
        else:
            y_cut = IV(y_286.hi)
            int_c_y154 = (psi154_y(y_cut) - psi154_y(y_lo)) + IV.frac(1, 2) * (psi154_y(y_hi) - psi154_y(y_cut))
        p2b_int = exp_sb * c74 * (delta_bjs * int_y74 + (IV(9) / sa2_lz2) * int_c_y154)
        lz_max_lo = IV(min(ln_z.lo, (sa_iv * ln_z - IV(3) * ln_11).lo))
        lu2_max_lo = IV(max(((sa_m1 / IV(3)) * ln_z).lo, ln_11.lo))
        p2b_end = eta_d(lz_max_lo) * eta_d(lu2_max_lo) * c74 * exp_sb * rat_sa_74
        p2b = p2b_int + p2b_end
    return p1 + b_j + p2a + p2b


def audit_support_theta74(primes_120k, mu74_lnum, mu74_hnum, kap74_hnum):
    alpha_d = Decimal('0.9')
    alpha_iv = IV.frac(9, 10)
    k_glob = Decimal('1.250')  # K_{7/4}^(7) = 5/4 across ALL primes p >= 11 and ALL real z >= 241!
    k_6450_target = Decimal('0.400')

    p7_6450 = [p for p in primes_120k if 7 <= p <= 6450]
    ln_p_lo = {p: ln28_dn(Decimal(p)) for p in p7_6450}
    ln_p_hi = {p: ln28_up(Decimal(p)) for p in p7_6450}

    K74_z = {}
    for z in p7_6450:
        if z == 7:
            continue
        if z > 43:
            break
        ops = [p for p in p7_6450 if p < z]
        d_th = []
        for mask in range(1 << len(ops)):
            ch = sorted([ops[i] for i in range(len(ops)) if (mask >> i) & 1], reverse=True)
            dm, pr = 0, 1
            for idx, q in enumerate(ch):
                if (idx + 1) % 2 == 0 and pr * (q ** 3) > dm:
                    dm = pr * (q ** 3)
                pr *= q
            d_th.append(dm)
        d_th.sort()
        iv_lz = ln_iv(IV(z))
        c0 = bisect.bisect_right(d_th, z * z)
        two_lz = IV(2) * iv_lz
        best_hi = (IV(c0) / (IV(z * z) / (two_lz * two_lz.sqrt() * two_lz.qrt()))).hi
        for dm in d_th:
            if dm > z * z:
                cnt = bisect.bisect_right(d_th, dm)
                s_iv = ln_iv(IV(dm)) / iv_lz
                slz = s_iv * iv_lz
                w_iv = (exp_iv(alpha_iv * (IV(2) - s_iv)) * IV(dm)) / (slz * slz.sqrt() * slz.qrt())
                ch_hi = (IV(cnt) / w_iv).hi
                if ch_hi > best_hi:
                    best_hi = ch_hi
        K74_z[z] = CTX28_HI.add(best_hi, Decimal('1e-24'))

    rows_by_q2 = {}
    for i2, q2 in enumerate(p7_6450):
        if q2 == 7:
            continue
        l2_lo, l2_hi = ln_p_lo[q2], ln_p_hi[q2]
        two_l2_lo = CTX28_LO.multiply(Decimal(2), l2_lo)
        tl2_lo, tl2_hi = CTX28_LO.multiply(Decimal(3), l2_lo), CTX28_HI.multiply(Decimal(3), l2_hi)
        rlist = []
        for q1 in p7_6450[i2 + 1:]:
            inv_qq = CTX28_HI.divide(Decimal(1), Decimal(q1 * q2))
            er = CTX28_HI.multiply(inv_qq, exp28_up(CTX28_HI.multiply(alpha_d, CTX28_HI.divide(ln_p_hi[q1], l2_lo))))
            rs1 = CTX28_HI.add(CTX28_HI.divide(ln_p_hi[q1], two_l2_lo), Decimal('1.5'))
            rs74 = CTX28_HI.multiply(inv_qq, pow74_28_up(rs1))
            rlist.append((q1, rs74, er, CTX28_LO.add(ln_p_lo[q1], tl2_lo), CTX28_HI.add(ln_p_hi[q1], tl2_hi)))
        rows_by_q2[q2] = rlist

    s_bins = [Decimal('2.0'), Decimal('2.18'), Decimal('2.38'), Decimal('2.62'), Decimal('2.90'), Decimal('3.22'), Decimal('3.60'), Decimal('4.0')]
    n_sb = len(s_bins)
    exp_a_1_plus_sa = [exp28_up(CTX28_HI.multiply(alpha_d, CTX28_HI.add(Decimal(1), sa))) for sa in s_bins]
    exp_a_sa_m2 = [exp28_up(CTX28_HI.multiply(alpha_d, CTX28_HI.subtract(sa, Decimal(2)))) for sa in s_bins]

    def cert_block_74(za, zb):
        logz_lo = ln28_dn(Decimal(za)) if za != zb else ln_p_lo[za]
        logz_hi = ln28_up(Decimal(zb)) if za != zb else ln_p_hi[zb]
        ops = [p for p in p7_6450 if p < zb]
        u2_lo_map = {q2: CTX28_LO.divide(ln_p_lo[q2], logz_hi) for q2 in ops if q2 >= 11}
        u2_hi_map = {q2: CTX28_HI.divide(ln_p_hi[q2], logz_lo) for q2 in ops if q2 >= 11}
        u1_hi_map = {q1: CTX28_HI.divide(ln_p_hi[q1], logz_lo) for q1 in ops}
        pi_lt_zb = bisect.bisect_left(primes_120k, zb)
        base_1 = pi_lt_zb - 2
        tots = []
        for b_idx, sa in enumerate(s_bins):
            if b_idx < n_sb - 1:
                zb_sb = exp28_up(CTX28_HI.multiply(s_bins[b_idx + 1], logz_hi))
                c7 = sum(1 for q1 in ops if q1 > 7 and Decimal(343 * q1) < zb_sb)
            else:
                c7 = max(0, pi_lt_zb - 4)
            arg_lo = CTX28_LO.subtract(CTX28_LO.multiply(sa, logz_lo), CTX28_HI.multiply(alpha_d, CTX28_HI.subtract(sa, Decimal(2))))
            slnz_hi = CTX28_HI.multiply(sa, logz_hi)
            w_sa_lo = CTX28_LO.divide(exp28_dn(arg_lo), pow74_28_up(slnz_hi))
            tots.append(CTX28_HI.divide(Decimal(base_1 + c7), w_sa_lo))
        for q2 in ops:
            if q2 == 7:
                continue
            u2_lo, u2_hi = u2_lo_map[q2], u2_hi_map[q2]
            kq2 = K74_z.get(q2, k_6450_target)
            two_u2 = CTX28_LO.multiply(Decimal(2), u2_lo)
            eneg = [CTX28_HI.multiply(exp_a_1_plus_sa[b_idx], exp28_up(-CTX28_LO.multiply(alpha_d, CTX28_LO.divide(s_bins[b_idx], u2_hi)))) for b_idx in range(n_sb)]
            fac_floor_exp = [CTX28_HI.multiply(pow74_28_up(CTX28_HI.divide(s_bins[b_idx], two_u2)), exp_a_sa_m2[b_idx]) for b_idx in range(n_sb)]
            for q1, rs74, er, lplo, lphi in rows_by_q2[q2]:
                if q1 >= zb:
                    break
                u1_hi = u1_hi_map[q1]
                sj_lo = CTX28_LO.divide(lplo, logz_hi)
                sj_hi = CTX28_HI.divide(lphi, logz_lo)
                cw_sj_hi = None
                ker = CTX28_HI.multiply(kq2, er)
                inv_k = CTX28_HI.divide(kq2, Decimal(q1 * q2))
                for b_idx in range(n_sb - 1):
                    sa, sb = s_bins[b_idx], s_bins[b_idx + 1]
                    if sj_lo >= sb:
                        continue
                    if sa <= sj_lo:
                        if cw_sj_hi is None:
                            cw_sj_hi = CTX28_HI.multiply(kq2, CTX28_HI.multiply(rs74, exp28_up(CTX28_HI.multiply(alpha_d, CTX28_HI.subtract(sj_hi, Decimal(2))))))
                        tots[b_idx] = CTX28_HI.add(tots[b_idx], cw_sj_hi)
                    else:
                        rem_b = CTX28_LO.subtract(CTX28_LO.subtract(sa, u1_hi), u2_hi)
                        if rem_b <= two_u2:
                            tots[b_idx] = CTX28_HI.add(tots[b_idx], CTX28_HI.multiply(inv_k, fac_floor_exp[b_idx]))
                        else:
                            fac74 = pow74_28_up(CTX28_HI.divide(sa, rem_b))
                            tots[b_idx] = CTX28_HI.add(tots[b_idx], CTX28_HI.multiply(ker, CTX28_HI.multiply(eneg[b_idx], fac74)))
                rem_4 = CTX28_LO.subtract(CTX28_LO.subtract(Decimal(4), u1_hi), u2_hi)
                if rem_4 <= two_u2:
                    tots[-1] = CTX28_HI.add(tots[-1], CTX28_HI.multiply(inv_k, fac_floor_exp[-1]))
                else:
                    fac4_74 = pow74_28_up(CTX28_HI.divide(Decimal(4), rem_4))
                    tots[-1] = CTX28_HI.add(tots[-1], CTX28_HI.multiply(ker, CTX28_HI.multiply(eneg[-1], fac4_74)))
        return max(tots)

    for z in p7_6450:
        if 47 <= z <= 241:
            K74_z[z] = cert_block_74(z, z)
    max_prime_241 = max(K74_z.values())
    assert max_prime_241 < k_6450_target

    blocks_241_6450 = [241]
    while blocks_241_6450[-1] < 6450:
        blocks_241_6450.append(min(6450, (blocks_241_6450[-1] * 11) // 10 + 2))
    max_blk_6450 = Decimal(0)
    for i in range(len(blocks_241_6450) - 1):
        za, zb = blocks_241_6450[i], blocks_241_6450[i + 1]
        bh = cert_block_74(za, zb)
        for p in p7_6450:
            if za < p <= zb:
                K74_z[p] = bh
        if bh > max_blk_6450:
            max_blk_6450 = bh
        assert bh < k_6450_target, f'Discrete theta=7/4 block [{za}, {zb}] exceeded 0.400: {bh}'

    # Pure closed-form strong-induction RS62 positivity cascade covering [6450, 4,000,000] subset [2, 10^8]:
    ln11_lo, ln11_hi = ln28_dn(Decimal(11)), ln28_up(Decimal(11))
    ln286_hi = ln28_up(Decimal(286))
    two74_hi = pow74_28_up(Decimal(2))
    c74_hi = pow74_28_up(Decimal('1.5'))
    c53_74_hi = pow74_28_up(CTX28_HI.divide(Decimal(5), Decimal(3)))
    c75_74_hi = pow74_28_up(CTX28_HI.divide(Decimal(7), Decimal(5)))

    def int_te_28(a_int, b_int=None):
        inv_a = CTX28_HI.divide(Decimal(1), alpha_d)
        inv_a2 = CTX28_HI.multiply(inv_a, inv_a)
        ea = CTX28_HI.multiply(CTX28_HI.add(CTX28_HI.multiply(Decimal(a_int), inv_a), inv_a2), exp28_up(-CTX28_LO.multiply(alpha_d, Decimal(a_int - 4))))
        if b_int is None:
            return ea
        inv_a_lo = CTX28_LO.divide(Decimal(1), alpha_d)
        inv_a2_lo = CTX28_LO.multiply(inv_a_lo, inv_a_lo)
        eb = CTX28_LO.multiply(CTX28_LO.add(CTX28_LO.multiply(Decimal(b_int), inv_a_lo), inv_a2_lo), exp28_dn(-CTX28_HI.multiply(alpha_d, Decimal(b_int - 4))))
        return CTX28_HI.subtract(ea, eb)

    p2a_const_74 = CTX28_HI.add(
        CTX28_HI.multiply(two74_hi, int_te_28(4, 5)),
        CTX28_HI.add(CTX28_HI.multiply(c53_74_hi, int_te_28(5, 7)), CTX28_HI.multiply(c75_74_hi, int_te_28(7, None))),
    )

    def psi154_28_up(y):
        r_hi = qrt28_up(y)
        _, at_hi = atan28_bounds(r_hi)
        p74 = CTX28_HI.subtract(
            CTX28_HI.add(ln28_up(CTX28_HI.divide(CTX28_HI.add(Decimal(1), r_hi), CTX28_LO.subtract(Decimal(1), r_hi))), CTX28_HI.multiply(Decimal(2), at_hi)),
            CTX28_LO.divide(Decimal(4), CTX28_HI.multiply(Decimal(3), CTX28_HI.multiply(r_hi, CTX28_HI.multiply(r_hi, r_hi)))),
        )
        y74_hi = pow74_28_up(y)
        y114_hi = CTX28_HI.multiply(y, y74_hi)
        return CTX28_HI.subtract(p74, CTX28_LO.add(CTX28_LO.divide(Decimal(4), CTX28_HI.multiply(Decimal(7), y74_hi)), CTX28_LO.divide(Decimal(4), CTX28_HI.multiply(Decimal(11), y114_hi))))

    def psi154_28_dn(y):
        r_hi, r_lo = qrt28_up(y), qrt28_dn(y)
        at_lo, _ = atan28_bounds(r_lo)
        p74 = CTX28_LO.subtract(
            CTX28_LO.add(ln28_dn(CTX28_LO.divide(CTX28_LO.add(Decimal(1), r_lo), CTX28_HI.subtract(Decimal(1), r_hi))), CTX28_LO.multiply(Decimal(2), at_lo)),
            CTX28_HI.divide(Decimal(4), CTX28_LO.multiply(Decimal(3), CTX28_LO.multiply(r_lo, CTX28_LO.multiply(r_lo, r_lo)))),
        )
        y74_lo = pow74_28_dn(y)
        y114_lo = CTX28_LO.multiply(y, y74_lo)
        return CTX28_LO.subtract(p74, CTX28_HI.add(CTX28_HI.divide(Decimal(4), CTX28_LO.multiply(Decimal(7), y74_lo)), CTX28_HI.divide(Decimal(4), CTX28_LO.multiply(Decimal(11), y114_lo))))

    def k74_cap28_le1e8(za_int, zb_int, sa, sb):
        lz_lo, lz_hi = ln28_dn(Decimal(za_int)), ln28_up(Decimal(zb_int))
        lz_lo2 = CTX28_LO.multiply(lz_lo, lz_lo)
        u_min = CTX28_LO.divide(ln11_lo, lz_hi)
        esb = exp28_up(CTX28_HI.multiply(alpha_d, CTX28_HI.subtract(sb, Decimal(2))))
        sa_m1 = CTX28_LO.subtract(sa, Decimal(1))
        r_sa_hi = qrt28_up(CTX28_HI.divide(sa, sa_m1))
        r_sa_lo = qrt28_dn(CTX28_LO.divide(sa, CTX28_HI.subtract(sa, Decimal(1))))
        _, at_rsa_hi = atan28_bounds(r_sa_hi)
        psi_hi = CTX28_HI.add(
            CTX28_HI.divide(CTX28_HI.multiply(Decimal(4), CTX28_HI.multiply(r_sa_hi, CTX28_HI.multiply(r_sa_hi, r_sa_hi))), Decimal(3)),
            CTX28_HI.add(
                ln28_up(CTX28_HI.divide(CTX28_HI.subtract(r_sa_hi, Decimal(1)), CTX28_LO.add(r_sa_lo, Decimal(1)))),
                CTX28_HI.multiply(Decimal(2), at_rsa_hi),
            ),
        )
        mu_f = Decimal(mu74_hnum) / Decimal(10 ** 6) if psi_hi >= 0 else Decimal(mu74_lnum) / Decimal(10 ** 6)
        p1_hi = CTX28_HI.multiply(esb, CTX28_HI.add(CTX28_HI.multiply(mu_f, psi_hi), Decimal(kap74_hnum) / Decimal(10 ** 6)))
        rat_sa = pow74_28_up(CTX28_HI.divide(sa, sa_m1))
        bj_hi = CTX28_HI.multiply(CTX28_HI.divide(Decimal('0.5'), lz_lo2), CTX28_HI.multiply(Decimal(mu74_hnum) / Decimal(10 ** 6), CTX28_HI.multiply(esb, rat_sa)))
        sa2_lz2 = CTX28_LO.multiply(CTX28_LO.multiply(sa, sa), lz_lo2)
        p2a_int = CTX28_HI.multiply(esb, CTX28_HI.divide(p2a_const_74, sa2_lz2))
        l_q4 = CTX28_LO.multiply(CTX28_LO.multiply(Decimal('0.25'), sa), lz_lo)
        err_q4 = CTX28_HI.divide(Decimal('0.5') if l_q4 >= ln286_hi else Decimal(1), CTX28_LO.multiply(l_q4, l_q4))
        p2a_hi = CTX28_HI.add(p2a_int, CTX28_HI.multiply(err_q4, CTX28_HI.multiply(esb, CTX28_HI.multiply(two74_hi, CTX28_HI.divide(Decimal(16), sa2_lz2)))))
        ylo = max(CTX28_LO.subtract(Decimal(1), CTX28_HI.divide(Decimal(1), sa)), CTX28_LO.divide(CTX28_LO.multiply(Decimal(3), u_min), sb))
        yhi = Decimal('0.75')
        p2b_hi = Decimal(0)
        if ylo < yhi:
            y286 = CTX28_HI.divide(CTX28_HI.multiply(Decimal(3), ln286_hi), CTX28_LO.multiply(sa, lz_lo))
            if y286 <= ylo:
                icy = CTX28_HI.multiply(Decimal('0.5'), CTX28_HI.subtract(psi154_28_up(yhi), psi154_28_dn(ylo)))
            elif y286 >= yhi:
                icy = CTX28_HI.subtract(psi154_28_up(yhi), psi154_28_dn(ylo))
            else:
                icy = CTX28_HI.add(CTX28_HI.subtract(psi154_28_up(y286), psi154_28_dn(ylo)), CTX28_HI.multiply(Decimal('0.5'), CTX28_HI.subtract(psi154_28_up(yhi), psi154_28_dn(y286))))
            p2b_int = CTX28_HI.multiply(CTX28_HI.multiply(esb, c74_hi), CTX28_HI.multiply(CTX28_HI.divide(Decimal(9), sa2_lz2), icy))
            lz_max_lo = min(lz_lo, CTX28_LO.subtract(CTX28_LO.multiply(sa, lz_lo), CTX28_HI.multiply(Decimal(3), ln11_hi)))
            lu2_max_lo = max(CTX28_LO.multiply(CTX28_LO.divide(sa_m1, Decimal(3)), lz_lo), ln11_lo)
            e_zm = CTX28_HI.divide(Decimal('0.5') if lz_max_lo >= ln286_hi else Decimal(1), CTX28_LO.multiply(lz_max_lo, lz_max_lo))
            e_u2m = CTX28_HI.divide(Decimal('0.5') if lu2_max_lo >= ln286_hi else Decimal(1), CTX28_LO.multiply(lu2_max_lo, lu2_max_lo))
            p2b_hi = CTX28_HI.add(p2b_int, CTX28_HI.multiply(CTX28_HI.multiply(e_zm, e_u2m), CTX28_HI.multiply(c74_hi, CTX28_HI.multiply(esb, rat_sa))))
        return CTX28_HI.add(p1_hi, CTX28_HI.add(bj_hi, CTX28_HI.add(p2a_hi, p2b_hi)))

    cascade_steps = [
        (6450, 9000, Decimal('3.85')),
        (9000, 13800, Decimal('3.82')),
        (13800, 22000, Decimal('3.80')),
        (22000, 37000, Decimal('3.76')),
        (37000, 68000, Decimal('3.70')),
        (68000, 185000, Decimal('3.66')),
        (185000, 660000, Decimal('3.60')),
        (660000, 2200000, Decimal('3.55')),
        (2200000, 4000000, Decimal('3.55')),
        (4000000, 20000000, Decimal('3.50')),
    ]
    K_prev = max(max_prime_241, max_blk_6450)
    stage_bounds = [(6450, K_prev)]
    cascade_report = {}
    for za, zb, scut in cascade_steps:
        s_num = int((scut * Decimal(100)).to_integral_value())
        assert (zb ** s_num) <= (za ** 400), f'Power condition failed at [{za}, {zb}], scut={scut}'
        cells_low = [Decimal(2) + Decimal(m) / Decimal(200) for m in range(int((scut - Decimal(2)) * 200) + 1)]
        cells_high = [scut + Decimal(m) / Decimal(200) for m in range(int((Decimal(4) - scut) * 200) + 1)]
        sup_low = max(k74_cap28_le1e8(za, zb, cells_low[i], cells_low[i + 1]) for i in range(len(cells_low) - 1))
        sup_high = max(k74_cap28_le1e8(za, zb, cells_high[i], cells_high[i + 1]) for i in range(len(cells_high) - 1))
        assert sup_high < Decimal(1), f'sup_high >= 1 on [{za}, {zb}]: {sup_high}'
        lza_hi = ln28_up(Decimal(za))
        lza_34 = CTX28_HI.multiply(sqrt28_up(lza_hi), qrt28_up(lza_hi))
        inh = CTX28_HI.divide(CTX28_HI.multiply(Decimal('8.4434'), lza_34), Decimal(za))
        k_low = CTX28_HI.add(inh, CTX28_HI.multiply(K_prev, sup_low))
        k_fp = CTX28_HI.divide(inh, CTX28_LO.subtract(Decimal(1), sup_high))
        K_prev = max(K_prev, k_low, k_fp)
        assert K_prev < k_glob, f'Cascade K_prev exceeded 1 on [{za}, {zb}]: {K_prev}'
        stage_bounds.append((zb, K_prev))
        cascade_report[f'[{za}, {zb}]'] = str(CTX_HI.quantize(K_prev, Decimal('1e-8')))

    s_grid_iv = [IV(2) + IV.frac(m, 400) for m in range(80)] + [IV.frac(22, 10) + IV.frac(9 * m, 2000) for m in range(400)]
    sup_20m = Decimal(0)
    for i in range(len(s_grid_iv)):
        sa = s_grid_iv[i]
        sb = IV(4) if i == len(s_grid_iv) - 1 else s_grid_iv[i + 1]
        if sb.hi > Decimal(4):
            sb = IV(4)
        v = k74_bar_iv(20000000, sa, sb, mu74_lnum, mu74_hnum, kap74_hnum).hi
        if v > sup_20m:
            sup_20m = v
    assert sup_20m < Decimal(1), f'sup_20m >= 1: {sup_20m}'
    ln_20m = ln_iv(IV(20000000))
    inh_20m = (IV.frac(84434, 10000) * ln_20m.sqrt() * ln_20m.qrt()) / IV(20000000)
    clos_20m = inh_20m + IV.frac(5, 4) * IV(sup_20m)
    assert clos_20m.hi < k_glob, f'[2e7, inf) failed: {clos_20m.hi}'

    report = {
        'K_global_74_certified': '5/4 (1.250)',
        'alpha_tilt': '9/10',
        'mu74_certified_rational_bracket': f'[{mu74_lnum}/10^6, {mu74_hnum}/10^6]',
        'kappa74_certified_rational_upper': f'{kap74_hnum}/10^6',
        'K74_at_13_peak': str(CTX_HI.quantize(K74_z[13], Decimal('1e-8'))),
        'max_prime_le_241': str(CTX_HI.quantize(max_prime_241, Decimal('1e-8'))),
        'max_discrete_block_241_to_6450': str(CTX_HI.quantize(max_blk_6450, Decimal('1e-8'))),
        'rs62_cascade_6450_to_20000000': cascade_report,
        'sup_K74_bar_at_20000000': str(CTX_HI.quantize(sup_20m, Decimal('1e-8'))),
        'closure_at_20000000_inf': fmt_hi(clos_20m),
    }
    return report, K74_z, stage_bounds


def audit_all(h_bounds, H_bounds):
    t_start_ns = time.perf_counter_ns()
    primes_120k = primes_upto(120000)
    gamma_report = audit_gamma_and_codd()
    mertens_report = audit_mertens_9_rungs_and_bjs_delta(primes_120k)
    theta1_report = audit_support_theta1_pass51()
    mu0_lnum, mu0_hnum, kap_hnum = certify_theta32_moments()
    theta32_report, K32_z = audit_support_theta32_v217(primes_120k, mu0_lnum, mu0_hnum, kap_hnum)
    mu74_lnum, mu74_hnum, kap74_hnum = certify_theta74_moments()
    theta74_report, K74_z, stage74_bounds = audit_support_theta74(primes_120k, mu74_lnum, mu74_hnum, kap74_hnum)

    k32_cap = Decimal('0.170')
    k32_cap_iv = IV.frac(17, 100)
    k74_glob = Decimal('1.250')
    k74_glob_iv = IV.frac(5, 4)
    gamma_lo_iv = IV(Decimal('0.577215664901523'))  # SiblingExports47.export_euler_gamma_bounds47
    exc5_diffs_iv = [(qp, IV(CTX28_HI.subtract(K32_z[qp], k32_cap))) for qp in (11, 13, 17, 19, 23)]

    p_11_118k = [p for p in primes_120k if 11 <= p <= 118000]
    ln_all_lo = [ln28_dn(Decimal(p)) for p in p_11_118k]
    ln_all_hi = [ln28_up(Decimal(p)) for p in p_11_118k]

    def lookup_k74_prime(q2):
        if q2 in K74_z:
            return K74_z[q2]
        for zb_st, kv_st in stage74_bounds:
            if q2 <= zb_st:
                return kv_st
        return k74_glob

    def subwindow_keff_ctx28(za_int, zb_int, sk_frac, is_74=False):
        s_lo = CTX28_LO.divide(Decimal(sk_frac.numerator), Decimal(sk_frac.denominator))
        s_hi = CTX28_HI.divide(Decimal(sk_frac.numerator), Decimal(sk_frac.denominator))
        alpha_d = Decimal('0.9') if is_74 else Decimal(1)
        pts = [za_int]
        while pts[-1] < zb_int:
            pts.append(min(zb_int, max(pts[-1] + 500, (pts[-1] * 33) // 25)))
        best_sub = Decimal(0)
        for j in range(len(pts) - 1):
            a, b = pts[j], pts[j + 1]
            la_lo, la_hi, lb_hi = ln28_dn(Decimal(a)), ln28_up(Decimal(a)), ln28_up(Decimal(b))
            pi_b = bisect.bisect_left(primes_120k, b)
            arg_lo = CTX28_LO.subtract(CTX28_LO.multiply(s_lo, la_lo), CTX28_HI.multiply(alpha_d, CTX28_HI.subtract(s_hi, Decimal(2))))
            sla_hi = CTX28_HI.multiply(s_hi, la_hi)
            denom_w = pow74_28_up(sla_hi) if is_74 else CTX28_HI.multiply(sla_hi, sqrt28_up(sla_hi))
            w_a_lo = CTX28_LO.divide(exp28_dn(arg_lo), denom_w)
            inh1 = CTX28_HI.divide(Decimal(2 * pi_b - 6), w_a_lo)
            if is_74:
                la_34 = CTX28_HI.multiply(sqrt28_up(la_hi), qrt28_up(la_hi))
                inh2 = CTX28_HI.divide(CTX28_HI.multiply(Decimal('8.4434'), la_34), Decimal(a))
            else:
                inh2 = CTX28_HI.divide(CTX28_HI.multiply(Decimal('7.0997'), sqrt28_up(la_hi)), Decimal(a))
            tot = min(inh1, inh2)
            es = exp28_up(CTX28_HI.multiply(alpha_d, CTX28_HI.subtract(s_hi, Decimal(2))))
            slb_hi = CTX28_HI.multiply(s_hi, lb_hi)
            i_end_b = bisect.bisect_left(p_11_118k, b)
            for i2 in range(i_end_b):
                q2 = p_11_118k[i2]
                l2_lo, l2_hi = ln_all_lo[i2], ln_all_hi[i2]
                if CTX28_LO.multiply(Decimal(4), l2_lo) >= slb_hi:
                    break
                kq2 = lookup_k74_prime(q2) if is_74 else K32_z.get(q2, k32_cap)
                tl2_lo, tl2_hi = CTX28_LO.multiply(Decimal(3), l2_lo), CTX28_HI.multiply(Decimal(3), l2_hi)
                two_l2_lo = CTX28_LO.multiply(Decimal(2), l2_lo)
                l1_lim = CTX28_HI.subtract(slb_hi, tl2_lo)
                q1_lim = b if l1_lim >= lb_hi else int(CTX28_HI.to_integral_value(exp28_up(l1_lim))) + 2
                i1_end = bisect.bisect_left(p_11_118k, min(b, q1_lim), lo=i2 + 1, hi=i_end_b)
                for i1 in range(i2 + 1, i1_end):
                    q1 = p_11_118k[i1]
                    l1_lo, l1_hi = ln_all_lo[i1], ln_all_hi[i1]
                    if CTX28_LO.add(l1_lo, tl2_lo) >= slb_hi:
                        break
                    lact_hi = CTX28_HI.divide(CTX28_HI.add(l1_hi, tl2_hi), s_lo)
                    if la_lo >= l1_hi and la_lo >= lact_hi:
                        u1_hi = CTX28_HI.divide(l1_hi, la_lo)
                        u2_hi = CTX28_HI.divide(l2_hi, la_lo)
                        rem_lo = CTX28_LO.subtract(CTX28_LO.subtract(s_lo, u1_hi), u2_hi)
                        rat1 = CTX28_HI.divide(s_hi, rem_lo)
                        rat_th = pow74_28_up(rat1) if is_74 else CTX28_HI.multiply(rat1, sqrt28_up(rat1))
                        exp_arg = CTX28_HI.multiply(alpha_d, CTX28_HI.subtract(s_hi, CTX28_LO.divide(rem_lo, u2_hi)))
                        wh = CTX28_HI.multiply(rat_th, exp28_up(exp_arg))
                    else:
                        rat1 = CTX28_HI.divide(CTX28_HI.add(l1_hi, tl2_hi), two_l2_lo)
                        rat_th = pow74_28_up(rat1) if is_74 else CTX28_HI.multiply(rat1, sqrt28_up(rat1))
                        wh = CTX28_HI.multiply(rat_th, es)
                    tot = CTX28_HI.add(tot, CTX28_HI.multiply(CTX28_HI.divide(kq2, Decimal(q1 * q2)), wh))
            if tot > best_sub:
                best_sub = tot
        return best_sub, len(pts) - 1

    # V2.50 rungs: certified first-party caps for z = p_x + 1 <= 4.6e7 (p_x < 45,999,999),
    # and conservative BJS25 Table 1 uniform C_2 <= 150 envelope for z >= 4.6e7 (p_x >= 45,999,999); Lean separately certifies fixed-eps row (7/25000, 150).
    # Column 4 is kept as a conservative reference cap (150 on all rungs); Column 5 is the V2.50 primary cap.
    rungs = [
        (3037,     3024,    IV.frac(197, 100000),   IV(150), IV.frac(1931973, 25000)),   # 0
        (4327,     4328,    IV.frac(1, 600),        IV(150), IV.frac(9458237, 125000)),  # 1
        (7057,     7058,    IV.frac(1, 800),        IV(150), IV.frac(73556441, 1000000)),# 2
        (10391,    10392,   IV.frac(1, 1000),       IV(150), IV.frac(14469213, 200000)), # 3
        (36293,    10392,   IV.frac(1, 1000),       IV(150), IV.frac(14469213, 200000)), # 4
        (117427,   117415,  IV.frac(1, 2000),       IV(150), IV.frac(7004049, 100000)),  # 5
        (839731,   839729,  IV.frac(16, 100000),    IV(150), IV.frac(34277253, 500000)), # 6
        (3000017,  3000000, IV.frac(78, 1000000),   IV(150), IV.frac(34102731, 500000)), # 7
        (45999999, 3000000, IV.frac(78, 1000000),   IV(150), IV(150)),                   # 8 (split at z = 4.6e7)
        (10**10,   3000000, IV.frac(78, 1000000),   IV(150), IV(150)),                   # 9
        (10**14,   10**14,  IV.frac(253, 10000000), IV(150), IV(150)),                   # 10
        (10**20,   10**20,  IV.frac(88, 10000000),  IV(150), IV(150)),                   # 11
    ]

    ke32_cache = {}
    def get_keff32_iv(tk, tnext_or_none, sk_frac):
        sk_iv = IV.frac(sk_frac.numerator, sk_frac.denominator)
        if tnext_or_none is not None and tnext_or_none <= 120000:
            key = (tk + 1, tnext_or_none + 1, sk_frac)
            if key not in ke32_cache:
                val, nsub = subwindow_keff_ctx28(tk + 1, tnext_or_none + 1, sk_frac, is_74=False)
                ke32_cache[key] = (IV(val), f'direct_prime_pair_sum ({nsub} subwindows)')
            return ke32_cache[key]
        if tk + 1 < 12168:
            return k32_cap_iv, 'uniform_17_over_100_cap'
        z_iv = IV(tk + 1)
        ln_z = ln_iv(z_iv)
        kv = k32_bar_v217_iv(tk + 1, sk_iv, sk_iv, mu0_lnum, mu0_hnum, kap_hnum)
        ke_an = (IV.frac(70997, 10000) * ln_z.sqrt()) / z_iv + k32_cap_iv * kv
        for qp_e, dq_e in exc5_diffs_iv:
            ke_an = ke_an + dq_e * row_excess_iv(qp_e, tk + 1, sk_iv, sk_iv, 3, 2, 1, 1)
        if ke_an.hi > k32_cap:
            return k32_cap_iv, 'uniform_17_over_100_cap'
        return ke_an, 'closed_form_eq_K32'

    ke74_cache = {}
    def get_keff74_iv(tk, tnext_or_none, sk_frac):
        sk_iv = IV.frac(sk_frac.numerator, sk_frac.denominator)
        if tnext_or_none is not None and tnext_or_none <= 11000:
            key = (tk + 1, tnext_or_none + 1, sk_frac)
            if key not in ke74_cache:
                val, nsub = subwindow_keff_ctx28(tk + 1, tnext_or_none + 1, sk_frac, is_74=True)
                ke74_cache[key] = (IV(val), f'direct_prime_pair_sum ({nsub} subwindows)')
            return ke74_cache[key]
        stage_cap_iv = None
        if tnext_or_none is not None:
            for zb_st, kv_st in stage74_bounds:
                if tnext_or_none + 1 <= zb_st:
                    stage_cap_iv = IV(kv_st)
                    break
        z_iv = IV(tk + 1)
        ln_z = ln_iv(z_iv)
        kv = k74_bar_iv(tk + 1, sk_iv, sk_iv, mu74_lnum, mu74_hnum, kap74_hnum)
        ke_an = (IV.frac(84434, 10000) * ln_z.sqrt() * ln_z.qrt()) / z_iv + k74_glob_iv * kv
        best_iv, best_m = ke_an, 'closed_form_eq_K74'
        if stage_cap_iv is not None and stage_cap_iv.hi < best_iv.hi:
            best_iv, best_m = stage_cap_iv, 'cascade_stage_cap'
        if best_iv.hi > k74_glob:
            return k74_glob_iv, 'uniform_five_quarters_cap'
        return best_iv, best_m

    # First-principles verification of Li(y) > Li_3(y) := (y/ln y)*(1 + 1/ln y + 2/ln^2 y + 6/ln^3 y)
    # for all y >= 3,037 (since d/dy(Li(y) - Li_3(y)) = 24 / ln^5(y) > 0 and 1/ln(t) is convex):
    ln2_iv = ln_iv(IV(2))
    li2_lo = gamma_lo_iv + ln_any_iv(ln2_iv)
    pwr_ln2 = IV(1)
    fact_k = 1
    for k_idx in range(1, 20):
        pwr_ln2 = pwr_ln2 * ln2_iv
        fact_k *= k_idx
        li2_lo = li2_lo + pwr_ln2 / IV(k_idx * fact_k)
    int_li_lo = IV(0)
    for i_bin in range(280):
        mid_t = IV(2) + IV.frac(2 * i_bin + 1, 40)
        int_li_lo = int_li_lo + IV.frac(1, 20) / ln_any_iv(mid_t)
    for m_bin in range(16, 3037):
        mid_t = IV(m_bin) + IV.frac(1, 2)
        int_li_lo = int_li_lo + IV(1) / ln_any_iv(mid_t)
    li_3037_lo = li2_lo + int_li_lo
    y3037 = IV(3037)
    ly3037 = ln_iv(y3037)
    li3_3037_hi = (y3037 / ly3037) * (IV(1) + IV(1) / ly3037 + IV(2) / (ly3037 * ly3037) + IV(6) / (ly3037 * ly3037 * ly3037))
    assert li_3037_lo.lo > li3_3037_hi.hi

    # Precompute outward-rounded CTX28 prime logs for exact prime scans on x in [1, 11080]:
    max_exact_x = 11080
    ln_px1_lo_arr = [Decimal(0)] * (max_exact_x + 1)
    ln_px1_hi_arr = [Decimal(0)] * (max_exact_x + 1)
    ln_xp2_lo_arr = [Decimal(0)] * (max_exact_x + 1)
    ln_xp2_hi_arr = [Decimal(0)] * (max_exact_x + 1)
    for x_i in range(1, max_exact_x + 1):
        px_i = primes_120k[x_i - 1]
        ln_px1_lo_arr[x_i] = ln28_dn(Decimal(px_i + 1))
        ln_px1_hi_arr[x_i] = ln28_up(Decimal(px_i + 1))
        ln_xp2_lo_arr[x_i] = ln28_dn(Decimal(x_i + 2))
        ln_xp2_hi_arr[x_i] = ln28_up(Decimal(x_i + 2))

    def pow28_iv(b_lo, b_hi, e_num, e_den):
        e_lo = CTX28_LO.divide(Decimal(e_num), Decimal(e_den))
        e_hi = CTX28_HI.divide(Decimal(e_num), Decimal(e_den))
        lb_lo, lb_hi = ln28_dn(b_lo), ln28_up(b_hi)
        p1 = [CTX28_LO.multiply(lb_lo, e_lo), CTX28_LO.multiply(lb_lo, e_hi), CTX28_LO.multiply(lb_hi, e_lo), CTX28_LO.multiply(lb_hi, e_hi)]
        p2 = [CTX28_HI.multiply(lb_lo, e_lo), CTX28_HI.multiply(lb_lo, e_hi), CTX28_HI.multiply(lb_hi, e_lo), CTX28_HI.multiply(lb_hi, e_hi)]
        return exp28_dn(min(p1)), exp28_up(max(p2))

    def x_bounds_for_prime_window(tk, tnext_or_none):
        if tk <= 117427:
            x_lo = primes_120k.index(tk) + 1
        else:
            lt_hi = ln28_up(Decimal(tk))
            x_lo = int(CTX28_HI.to_integral_value(CTX28_LO.divide(Decimal(tk), CTX28_HI.subtract(lt_hi, Decimal('0.5')))))
        if tnext_or_none is None:
            x_hi = None
        elif tnext_or_none <= 117427:
            x_hi = primes_120k.index(tnext_or_none)
        else:
            ltn_lo = ln28_dn(Decimal(tnext_or_none))
            x_hi = int(CTX28_LO.to_integral_value(CTX28_HI.divide(Decimal(tnext_or_none), CTX28_LO.subtract(ltn_lo, Decimal('1.5')))))
        return x_lo, x_hi

    r_win_cache = {}
    def bound_R_on_window(tk, tnext_or_none, s_frac, theta_frac):
        key = (tk, tnext_or_none, s_frac, theta_frac)
        if key in r_win_cache:
            return r_win_cache[key]
        sn, sd = s_frac.numerator, s_frac.denominator
        tm1 = theta_frac - Fraction(1, 1)
        tn_m1, td_m1 = tm1.numerator, tm1.denominator
        diff = s_frac - tm1
        dn, dd = diff.numerator, diff.denominator
        x_lo, x_hi = x_bounds_for_prime_window(tk, tnext_or_none)
        best = Decimal(0)
        if x_lo <= max_exact_x:
            scan_end = min(max_exact_x, x_hi) if x_hi is not None else max_exact_x
            for x_i in range(x_lo, scan_end + 1):
                px_d = Decimal(primes_120k[x_i - 1])
                nb_hi = CTX28_HI.divide(px_d, CTX28_LO.multiply(Decimal(x_i), ln_xp2_lo_arr[x_i]))
                nb_lo = CTX28_LO.divide(px_d, CTX28_HI.multiply(Decimal(x_i), ln_xp2_hi_arr[x_i]))
                _, num_hi = pow28_iv(nb_lo, nb_hi, sn, sd)
                db_lo = CTX28_LO.divide(ln_px1_lo_arr[x_i], ln_xp2_hi_arr[x_i])
                db_hi = CTX28_HI.divide(ln_px1_hi_arr[x_i], ln_xp2_lo_arr[x_i])
                den_lo, _ = pow28_iv(db_lo, db_hi, tn_m1, td_m1)
                val = CTX28_HI.divide(num_hi, den_lo)
                if val > best:
                    best = val
            if x_hi is not None and x_hi <= max_exact_x:
                r_win_cache[key] = (best, f'exact_prime_scan_[{x_lo},{x_hi}]')
                return r_win_cache[key]
            x_an_lo = max_exact_x + 1
        else:
            x_an_lo = x_lo

        y_start = ln28_dn(Decimal(x_an_lo))
        y_cap = Decimal(100) if x_hi is None else min(Decimal(100), ln28_up(Decimal(x_hi)))
        if y_start < y_cap:
            n_cells = max(1, int(CTX28_HI.to_integral_value(CTX28_HI.divide(CTX28_HI.subtract(y_cap, y_start), Decimal('0.20')))))
            step = CTX28_HI.divide(CTX28_HI.subtract(y_cap, y_start), Decimal(n_cells))
            for i_c in range(n_cells):
                ya = CTX28_LO.add(y_start, CTX28_LO.multiply(Decimal(i_c), step))
                yb = min(y_cap, CTX28_HI.add(y_start, CTX28_HI.multiply(Decimal(i_c + 1), step)))
                wa, wb = ln28_dn(ya), ln28_up(yb)
                if wa <= Decimal(3) <= wb:
                    quad_hi = Decimal(9)
                else:
                    q1 = CTX28_HI.subtract(CTX28_HI.multiply(Decimal(6), wa), CTX28_LO.multiply(wa, wa))
                    q2 = CTX28_HI.subtract(CTX28_HI.multiply(Decimal(6), wb), CTX28_LO.multiply(wb, wb))
                    quad_hi = max(q1, q2)
                t1 = CTX28_HI.subtract(CTX28_HI.add(yb, wb), Decimal(1))
                t2 = CTX28_HI.divide(CTX28_HI.subtract(wb, Decimal(2)), ya)
                t3 = CTX28_HI.divide(quad_hi, CTX28_LO.multiply(Decimal(2), CTX28_LO.multiply(ya, ya)))
                L_ax_hi = CTX28_HI.add(t1, CTX28_HI.add(t2, t3))
                L0_lo, L0_hi = CTX28_LO.add(ya, wa), CTX28_HI.add(yb, wb)
                sqL0_lo, sqL0_hi = sqrt28_dn(L0_lo), sqrt28_up(L0_hi)
                eps1 = CTX28_HI.multiply(Decimal('0.2795'), CTX28_HI.multiply(qrt28_up(L0_hi), exp28_up(-CTX28_LO.multiply(Decimal('0.3936'), sqL0_lo))))
                eps4 = CTX28_HI.multiply(Decimal('9.2211'), CTX28_HI.multiply(CTX28_HI.multiply(L0_hi, sqL0_hi), exp28_up(-CTX28_LO.multiply(Decimal('0.8476'), sqL0_lo))))
                eps_v = min(eps1, eps4)
                Lp_hi = CTX28_HI.add(yb, ln28_up(L0_hi))
                Lp2_hi = CTX28_HI.multiply(Lp_hi, Lp_hi)
                Lp3_hi = CTX28_HI.multiply(Lp2_hi, Lp_hi)
                den_g3_lo = CTX28_LO.add(Decimal(1), CTX28_LO.add(CTX28_LO.divide(Decimal(1), Lp_hi), CTX28_LO.add(CTX28_LO.divide(Decimal(2), Lp2_hi), CTX28_LO.divide(Decimal(6), Lp3_hi))))
                L_vis_hi = CTX28_HI.multiply(CTX28_HI.add(Decimal(1), eps_v), CTX28_HI.divide(Lp_hi, den_g3_lo))
                L_hi = min(L_ax_hi, L_vis_hi)
                _, num_hi = pow28_iv(L_hi, L_hi, sn, sd)
                d1_lo, _ = pow28_iv(ya, ya, dn, dd)
                ya_pl = CTX28_LO.add(ya, ln28_dn(L_hi))
                d2_lo, _ = pow28_iv(ya_pl, ya_pl, tn_m1, td_m1)
                cval = CTX28_HI.divide(num_hi, CTX28_LO.multiply(d1_lo, d2_lo))
                if cval > best:
                    best = cval
        if x_hi is None or ln28_up(Decimal(x_hi)) > Decimal(100):
            yt = max(Decimal(100), y_start)
            base_tail = CTX28_HI.add(Decimal(1), CTX28_HI.divide(ln28_up(yt), yt))
            _, tval = pow28_iv(base_tail, base_tail, dn, dd)
            if tval > best:
                best = tval
        r_win_cache[key] = (best, f'axler_visser_cells_from_x_{x_an_lo}')
        return r_win_cache[key]

    # V2.50 schedules with explicit split at p_x = 45,999,999 (z = 4.6e7):
    schedules_32 = [
        ('41/20', Fraction(41, 20), Decimal('2.17'), Decimal('10.0'), Decimal('0.759'), Decimal('10.0'), Decimal('2.63'), Decimal('10.0'), [
            (0, Fraction(227, 100)), (1, Fraction(223, 100)), (2, Fraction(11, 5)),
            (3, Fraction(217, 100)), (4, Fraction(54, 25)), (5, Fraction(211, 100)),
            (6, Fraction(41, 20)), (8, Fraction(41, 20)),
        ]),
        ('101/50', Fraction(101, 50), Decimal('4.92'), Decimal('10.0'), Decimal('1.03'), Decimal('10.0'), Decimal('5.70'), Decimal('10.0'), [
            (0, Fraction(227, 100)), (1, Fraction(223, 100)), (2, Fraction(11, 5)),
            (3, Fraction(217, 100)), (4, Fraction(54, 25)), (5, Fraction(211, 100)),
            (6, Fraction(52, 25)), (7, Fraction(203, 100)), (8, Fraction(203, 100)),
            (9, Fraction(1013, 500)), (10, Fraction(253, 125)), (11, Fraction(101, 50)),
        ]),
        ('201/100', Fraction(201, 100), Decimal('8.40'), Decimal('20.0'), Decimal('1.29'), Decimal('10.0'), Decimal('9.24'), Decimal('20.0'), [
            (0, Fraction(227, 100)), (1, Fraction(223, 100)), (2, Fraction(11, 5)),
            (3, Fraction(217, 100)), (4, Fraction(54, 25)), (5, Fraction(211, 100)),
            (6, Fraction(52, 25)), (7, Fraction(41, 20)), (8, Fraction(41, 20)),
            (9, Fraction(51, 25)), (10, Fraction(101, 50)), (11, Fraction(201, 100)),
        ]),
        ('11/5', Fraction(11, 5), Decimal('0.62'), Decimal('10.0'), Decimal('0.244'), Decimal('10.0'), Decimal('1.71'), Decimal('10.0'), [
            (0, Fraction(227, 100)), (1, Fraction(223, 100)), (2, Fraction(11, 5)),
            (3, Fraction(11, 5)), (4, Fraction(11, 5)), (8, Fraction(11, 5)),
        ]),
        ('5/2', Fraction(5, 2), Decimal('0.186'), Decimal('10.0'), Decimal('0.0637'), Decimal('10.0'), Decimal('1.66'), Decimal('10.0'), [
            (0, Fraction(5, 2)), (8, Fraction(5, 2)),
        ]),
    ]

    schedule_reports_32 = {}
    for label, s_frac, clog_st, clog_v4_st, cpln_st, cpln_v4_st, cidx_st, cidx_v4_st, rows in schedules_32:
        s_star = IV.frac(s_frac.numerator, s_frac.denominator)
        max_lv, max_lc, max_pv, max_pc, max_iv, max_ic = Decimal(0), Decimal(0), Decimal(0), Decimal(0), Decimal(0), Decimal(0)
        win_list = []
        for pos, (r_idx, sk_frac) in enumerate(rows):
            tk, zk, epsk, c2c, c2v = rungs[r_idx]
            sk = IV.frac(sk_frac.numerator, sk_frac.denominator)
            tnext = None if pos == len(rows) - 1 else rungs[rows[pos + 1][0]][0]
            tnext_str = 'inf' if tnext is None else str(tnext)
            ke32, ke32_method = get_keff32_iv(tk, tnext, sk_frac)
            t_iv = IV(tk)
            z_iv = t_iv + IV(1)
            ln_z = ln_iv(z_iv)
            sq_lnz = ln_z.sqrt()
            ec = IV(1) - IV(1) / (IV(2) * ln_z * ln_z)
            t_s = pow_iv(t_iv, sk)
            ceil_l = sq_lnz / t_s
            outs = []
            for c2_iv in (c2v, c2c):
                sl = (IV(4) / sk) * ln_iv(sk - IV(1)) - IV(2) * epsk * c2_iv * exp_iv(IV(2) - sk - gamma_lo_iv)
                assert sl.lo > 0
                a7 = (ke32 * exp_iv(IV(2) - sk) * pow_iv(IV(1) + IV(1) / t_iv, sk)) / ((sk * sk.sqrt()) * sl * ec)
                pl_w30 = IV.frac(56, 15) * a7 + ceil_l
                vs = (sl * ec) / ln_z
                lz = IV.frac(8, 5) / z_iv
                assert vs.lo > lz.hi
                pl_sub = (IV.frac(32, 15) * a7 + (IV.frac(32, 5) * sq_lnz) / (t_s * vs)) * (vs / (vs - lz)) + ceil_l
                pl = IV(min(pl_w30.lo, pl_sub.lo), max(pl_w30.hi, pl_sub.hi))
                pp = pl / sq_lnz
                if tnext is not None:
                    sp = pow_iv(IV(tnext), sk - s_star)
                    pl = pl * sp
                    pp = pp * sp
                outs.append((pl, pp, sl))
            (plv, ppv, slv), (plc, ppc, slc) = outs
            r_hi, r_meth = bound_R_on_window(tk, tnext, s_frac, Fraction(3, 2))
            idx_v = (plv * IV(r_hi)).hi
            idx_c = (plc * IV(r_hi)).hi
            max_lv = max(max_lv, plv.hi)
            max_lc = max(max_lc, plc.hi)
            max_pv = max(max_pv, ppv.hi)
            max_pc = max(max_pc, ppc.hi)
            max_iv = max(max_iv, idx_v)
            max_ic = max(max_ic, idx_c)
            win_list.append({
                'range': f'[{tk}, {tnext_str})',
                's_k': f'{sk_frac.numerator}/{sk_frac.denominator}',
                'K_eff_32_method': ke32_method,
                'K_eff_32_upper': fmt_hi(ke32),
                'slope_published_lower': fmt_lo(slv),
                'slope_v4_lower': fmt_lo(slc),
                'window_C_log_published_upper': fmt_hi(plv),
                'window_C_log_v4_upper': fmt_hi(plc),
                'window_C_plain_published_upper': fmt_hi(ppv),
                'window_C_plain_v4_upper': fmt_hi(ppc),
                'window_R_index_method': r_meth,
                'window_R_index_upper': str(CTX_HI.quantize(r_hi, Decimal('1e-8'))),
                'window_index_published_upper': str(CTX_HI.quantize(idx_v, Decimal('1e-8'))),
                'window_index_v4_upper': str(CTX_HI.quantize(idx_c, Decimal('1e-8'))),
            })
        assert max_lv < clog_st and max_lc < clog_v4_st, (label, max_lv, clog_st, max_lc, clog_v4_st)
        assert max_pv < cpln_st and max_pc < cpln_v4_st, (label, max_pv, cpln_st, max_pc, cpln_v4_st)
        assert max_iv < cidx_st and max_ic < cidx_v4_st, (label, max_iv, cidx_st, max_ic, cidx_v4_st)
        if label == '11/5':
            assert max_iv < Decimal('0.74')
        schedule_reports_32[label] = {
            'stated_C_log_published_primary': str(clog_st),
            'stated_C_log_v4_fallback': str(clog_v4_st),
            'stated_C_plain_published_primary': str(cpln_st),
            'stated_C_plain_v4_fallback': str(cpln_v4_st),
            'stated_index_published_primary_all_x_ge_1': str(cidx_st),
            'stated_index_v4_fallback_all_x_ge_1': str(cidx_v4_st),
            'analytic_C_log_published_upper': str(CTX_HI.quantize(max_lv, Decimal('1e-8'))),
            'analytic_C_log_v4_upper': str(CTX_HI.quantize(max_lc, Decimal('1e-8'))),
            'analytic_C_plain_published_upper': str(CTX_HI.quantize(max_pv, Decimal('1e-8'))),
            'analytic_C_plain_v4_upper': str(CTX_HI.quantize(max_pc, Decimal('1e-8'))),
            'analytic_index_published_x_ge_435_upper': str(CTX_HI.quantize(max_iv, Decimal('1e-8'))),
            'analytic_index_v4_x_ge_435_upper': str(CTX_HI.quantize(max_ic, Decimal('1e-8'))),
            'log_exponent_in_index_bound': f'{(s_frac - Fraction(1, 2)).numerator}/{(s_frac - Fraction(1, 2)).denominator}',
            'windows': win_list,
        }

    alpha_74_iv = IV.frac(9, 10)
    schedules_74 = [
        ('41/20', Fraction(41, 20), [
            (0, Fraction(227, 100)), (1, Fraction(223, 100)), (2, Fraction(11, 5)),
            (3, Fraction(217, 100)), (4, Fraction(54, 25)), (5, Fraction(211, 100)),
            (6, Fraction(41, 20)), (8, Fraction(41, 20)),
        ]),
        ('101/50', Fraction(101, 50), [
            (0, Fraction(227, 100)), (1, Fraction(223, 100)), (2, Fraction(11, 5)),
            (3, Fraction(217, 100)), (4, Fraction(54, 25)), (5, Fraction(211, 100)),
            (6, Fraction(52, 25)), (7, Fraction(101, 50)), (8, Fraction(101, 50)),
        ]),
        ('201/100', Fraction(201, 100), [
            (0, Fraction(227, 100)), (1, Fraction(223, 100)), (2, Fraction(11, 5)),
            (3, Fraction(217, 100)), (4, Fraction(54, 25)), (5, Fraction(211, 100)),
            (6, Fraction(52, 25)), (7, Fraction(41, 20)), (8, Fraction(41, 20)),
            (9, Fraction(51, 25)), (10, Fraction(101, 50)), (11, Fraction(201, 100)),
        ]),
    ]
    schedule_reports_74 = {}
    for label, s_frac, rows in schedules_74:
        s_star = IV.frac(s_frac.numerator, s_frac.denominator)
        max_lv, max_lc, max_iv, max_ic = Decimal(0), Decimal(0), Decimal(0), Decimal(0)
        win_list = []
        for pos, (r_idx, sk_frac) in enumerate(rows):
            tk, zk, epsk, c2c, c2v = rungs[r_idx]
            sk = IV.frac(sk_frac.numerator, sk_frac.denominator)
            tnext = None if pos == len(rows) - 1 else rungs[rows[pos + 1][0]][0]
            tnext_str = 'inf' if tnext is None else str(tnext)
            ke74, ke74_method = get_keff74_iv(tk, tnext, sk_frac)
            t_iv = IV(tk)
            z_iv = t_iv + IV(1)
            ln_z = ln_iv(z_iv)
            lnz_34 = ln_z.sqrt() * ln_z.qrt()
            ec = IV(1) - IV(1) / (IV(2) * ln_z * ln_z)
            t_s = pow_iv(t_iv, sk)
            ceil_l = lnz_34 / t_s
            sk_74 = sk * sk.sqrt() * sk.qrt()
            outs = []
            for c2_iv in (c2v, c2c):
                sl = (IV(4) / sk) * ln_iv(sk - IV(1)) - IV(2) * epsk * c2_iv * exp_iv(IV(2) - sk - gamma_lo_iv)
                assert sl.lo > 0
                a74 = (ke74 * exp_iv(alpha_74_iv * (IV(2) - sk)) * pow_iv(IV(1) + IV(1) / t_iv, sk)) / (sk_74 * sl * ec)
                pl_w30 = IV.frac(56, 15) * a74 + ceil_l
                vs = (sl * ec) / ln_z
                lz = IV.frac(8, 5) / z_iv
                assert vs.lo > lz.hi
                pl_sub = (IV.frac(32, 15) * a74 + (IV.frac(32, 5) * lnz_34) / (t_s * vs)) * (vs / (vs - lz)) + ceil_l
                pl = IV(min(pl_w30.lo, pl_sub.lo), max(pl_w30.hi, pl_sub.hi))
                if tnext is not None:
                    pl = pl * pow_iv(IV(tnext), sk - s_star)
                outs.append((pl, sl))
            (plv, _), (plc, _) = outs
            r_hi, r_meth = bound_R_on_window(tk, tnext, s_frac, Fraction(7, 4))
            idx_v = (plv * IV(r_hi)).hi
            idx_c = (plc * IV(r_hi)).hi
            max_lv = max(max_lv, plv.hi)
            max_lc = max(max_lc, plc.hi)
            max_iv = max(max_iv, idx_v)
            max_ic = max(max_ic, idx_c)
            win_list.append({
                'range': f'[{tk}, {tnext_str})',
                's_k': f'{sk_frac.numerator}/{sk_frac.denominator}',
                'K_eff_74_method': ke74_method,
                'K_eff_74_upper': fmt_hi(ke74),
                'window_C_damp74_published_upper': fmt_hi(plv),
                'window_C_damp74_v4_upper': fmt_hi(plc),
                'window_R_index74_method': r_meth,
                'window_R_index74_upper': str(CTX_HI.quantize(r_hi, Decimal('1e-8'))),
                'window_index74_published_upper': str(CTX_HI.quantize(idx_v, Decimal('1e-8'))),
                'window_index74_v4_upper': str(CTX_HI.quantize(idx_c, Decimal('1e-8'))),
            })
        st74_map = {
            '41/20': (Decimal('15.26'), Decimal('100.0'), Decimal('17.50'), Decimal('100.0')),
            '101/50': (Decimal('48.66'), Decimal('100.0'), Decimal('55.00'), Decimal('100.0')),
            '201/100': (Decimal('68.15'), Decimal('150.0'), Decimal('73.31'), Decimal('150.0')),
        }[label]
        assert max_lv < st74_map[0] and max_lc < st74_map[1], (label, max_lv, max_lc)
        assert max_iv < st74_map[2] and max_ic < st74_map[3], (label, max_iv, max_ic)
        schedule_reports_74[label] = {
            'stated_C_damp74_published_primary': str(st74_map[0]),
            'stated_C_damp74_v4_fallback': str(st74_map[1]),
            'stated_index74_published_primary_all_x_ge_1': str(st74_map[2]),
            'stated_index74_v4_fallback_all_x_ge_1': str(st74_map[3]),
            'analytic_C_damp74_published_upper': str(CTX_HI.quantize(max_lv, Decimal('1e-8'))),
            'analytic_C_damp74_v4_upper': str(CTX_HI.quantize(max_lc, Decimal('1e-8'))),
            'analytic_index74_published_x_ge_435_upper': str(CTX_HI.quantize(max_iv, Decimal('1e-8'))),
            'analytic_index74_v4_x_ge_435_upper': str(CTX_HI.quantize(max_ic, Decimal('1e-8'))),
            'log_exponent_in_index74_bound': f'{(s_frac - Fraction(3, 4)).numerator}/{(s_frac - Fraction(3, 4)).denominator}',
            'windows': win_list,
        }

    # Per-window pure-power constants (Corollary 1.4) for beta in {3, 5/2, 9/4, 11/5}:
    c_idx_11_5_v = IV(Decimal(schedule_reports_32['11/5']['analytic_index_published_x_ge_435_upper']))
    c_idx_11_5_c = IV(Decimal(schedule_reports_32['11/5']['analytic_index_v4_x_ge_435_upper']))
    ln_437 = ln_iv(IV(437))
    assert (IV(3) * ln_437).lo > Decimal(17)
    cubic_435_v = c_idx_11_5_v * pow_iv(ln_437, IV.frac(17, 10)) / pow_iv(IV(435), IV.frac(4, 5))
    cubic_435_c = c_idx_11_5_c * pow_iv(ln_437, IV.frac(17, 10)) / pow_iv(IV(435), IV.frac(4, 5))
    assert cubic_435_v.hi < Decimal(2) and cubic_435_c.hi < Decimal(2)

    def cert_pure_power_per_window(beta_f, base_sched):
        sf = Fraction(11, 5) if base_sched == '11/5' else Fraction(41, 20)
        delta_f = beta_f - sf
        alpha_f = sf - Fraction(1, 2)
        u_star_f = alpha_f / delta_f
        u_star_lo = CTX28_LO.divide(Decimal(u_star_f.numerator), Decimal(u_star_f.denominator))
        u_star_hi = CTX28_HI.divide(Decimal(u_star_f.numerator), Decimal(u_star_f.denominator))
        mv, mc = Decimal(0), Decimal(0)
        for w_row in schedule_reports_32[base_sched]['windows']:
            rng_p = w_row['range'][1:-1].split(', ')
            tk_w = int(rng_p[0])
            tn_w = None if rng_p[1] == 'inf' else int(rng_p[1])
            r_hi_w, _ = bound_R_on_window(tk_w, tn_w, sf, Fraction(3, 2))
            x_lo_w, x_hi_w = x_bounds_for_prime_window(tk_w, tn_w)
            u_lo_w = ln28_dn(Decimal(x_lo_w + 2))
            u_hi_w = None if x_hi_w is None else ln28_up(Decimal(x_hi_w + 2))
            _, corr_w = pow28_iv(Decimal(1), CTX28_HI.add(Decimal(1), CTX28_HI.divide(Decimal(2), Decimal(x_lo_w))), delta_f.numerator, delta_f.denominator)
            if u_hi_w is not None and u_hi_w <= u_star_lo:
                _, pu_n = pow28_iv(u_hi_w, u_hi_w, alpha_f.numerator, alpha_f.denominator)
                pu_d = exp28_dn(CTX28_LO.multiply(CTX28_LO.divide(Decimal(delta_f.numerator), Decimal(delta_f.denominator)), u_hi_w))
            elif u_lo_w >= u_star_hi:
                _, pu_n = pow28_iv(u_lo_w, u_lo_w, alpha_f.numerator, alpha_f.denominator)
                pu_d = exp28_dn(CTX28_LO.multiply(CTX28_LO.divide(Decimal(delta_f.numerator), Decimal(delta_f.denominator)), u_lo_w))
            else:
                _, pu_n = pow28_iv(u_star_lo, u_star_hi, alpha_f.numerator, alpha_f.denominator)
                pu_d = exp28_dn(CTX28_LO.multiply(CTX28_LO.divide(Decimal(delta_f.numerator), Decimal(delta_f.denominator)), u_star_lo))
            fac_w = CTX28_HI.multiply(r_hi_w, CTX28_HI.multiply(CTX28_HI.divide(pu_n, pu_d), corr_w))
            mv = max(mv, CTX28_HI.multiply(Decimal(w_row['window_C_log_published_upper']), fac_w))
            mc = max(mc, CTX28_HI.multiply(Decimal(w_row['window_C_log_v4_upper']), fac_w))
        return mv, mc

    pow25_v, pow25_c = cert_pure_power_per_window(Fraction(5, 2), '11/5')
    pow94_v, pow94_c = cert_pure_power_per_window(Fraction(9, 4), '41/20')
    pow115_v, pow115_c = cert_pure_power_per_window(Fraction(11, 5), '41/20')
    assert pow25_v < Decimal('2.57')
    assert pow94_v < Decimal('12.96')
    assert pow115_v < Decimal('20.82')

    # Corollary 1.5 (Explicit 3-tier variable-exponent psi(t) = min{60/ell^2, 280/ell^3, 570*exp(-sqrt(ell)/2)}):
    ell_1 = ln_any_iv(ln_any_iv(IV(17)))
    assert ell_1.lo > Decimal('1.04')
    u286_iv = IV(286)
    assert ((u286_iv / IV(285)) * (IV(1) + IV(1) / (IV(2) * ln_iv(u286_iv) * ln_iv(u286_iv)))).hi < (IV(1) + IV.frac(5, 8) / (ln_iv(u286_iv) * ln_iv(u286_iv))).lo
    cor15_report = {}
    # Tier 1: Quadratic 42 / ell(t)^2 (published Table 1 comparison: 60) via RS62 + DJ25
    for v_key, kappa_c, s_sub_c, c2_c, lmin_s in [
        ('v250_quadratic_kappa_78', 78, 77, IV(150), '88.30'),
    ]:
        lmin_iv = IV(Decimal(lmin_s))
        assert (IV(100 * kappa_c).sqrt() - lmin_iv).lo > Decimal('0.007')
        rho0_iv = IV(1) - (IV(3) * ln_any_iv(lmin_iv)) / lmin_iv
        ecoeff_iv = IV.frac(5, 8) / (rho0_iv * rho0_iv) + IV(Decimal('1e-20'))
        eps_m_iv = ecoeff_iv / (lmin_iv * lmin_iv)
        assert eps_m_iv.hi < Decimal('0.0005')
        ds_m_iv = IV(s_sub_c) / (lmin_iv * lmin_iv)
        assert ds_m_iv.hi < Decimal('0.01')
        s_hi_iv = IV(2) + ds_m_iv
        m_c_lo = (IV(4) / s_hi_iv) * IV(s_sub_c) * (IV(1) - ds_m_iv / IV(2))
        e_c_hi = IV(2) * ecoeff_iv * c2_c * exp_iv(IV(0) - gamma_lo_iv)
        sl_c_lo = m_c_lo - e_c_hi
        assert sl_c_lo.lo > Decimal(5)
        w_exp_iv = (ln_iv(IV(2)) * IV.frac(125506, 100000)) / (rho0_iv * lmin_iv * lmin_iv)
        assert w_exp_iv.hi < Decimal('0.001')
        cor15_report[v_key] = {
            'kappa': kappa_c,
            's_asymptotic_numerator': s_sub_c,
            'L_min': lmin_s,
            'rho_0_lower': fmt_lo(rho0_iv),
            'eps_max_at_L_min_upper': fmt_hi(eps_m_iv),
            'slope_coeff_lower': fmt_lo(sl_c_lo),
            'wheel_exp_coeff_upper': fmt_hi(w_exp_iv),
        }
    # Tier 2: Cubic 199 / ell(t)^3 (published Table 1 comparison: 280) via BFKNW26 Theorem 2(ii)
    for v_key, kappa3_c, s_sub3_c, c2_c, lmin3_s in [
        ('v250_cubic_kappa_357', 357, 356, IV(150), '32.926'),
    ]:
        lmin3_iv = IV(Decimal(lmin3_s))
        assert (pow_iv(IV(100 * kappa3_c), IV.frac(1, 3)) - lmin3_iv).lo > Decimal('0.0008')
        u0_3_min = exp_iv(lmin3_iv) / (lmin3_iv * lmin3_iv * lmin3_iv)
        assert u0_3_min.lo > Decimal(24284)
        rho0_3_iv = IV(1) - (IV(3) * ln_any_iv(lmin3_iv)) / lmin3_iv
        tail_u0_iv = (IV.frac(3, 2) / (u0_3_min - IV(1))) * (lmin3_iv * lmin3_iv * lmin3_iv)
        c3_num_iv = IV.frac(99944, 100000) * (IV(1) + IV(1) / (rho0_3_iv * rho0_3_iv * rho0_3_iv)) + tail_u0_iv
        y3_max_iv = c3_num_iv / (lmin3_iv * lmin3_iv * lmin3_iv)
        ecoeff3_iv = c3_num_iv * exp_iv(y3_max_iv)
        eps3_m_iv = ecoeff3_iv / (lmin3_iv * lmin3_iv * lmin3_iv)
        assert eps3_m_iv.hi < Decimal('0.0005')
        ds3_m_iv = IV(s_sub3_c) / (lmin3_iv * lmin3_iv * lmin3_iv)
        assert ds3_m_iv.hi < Decimal('0.012')
        s3_hi_iv = IV(2) + ds3_m_iv
        m3_c_lo = (IV(4) / s3_hi_iv) * IV(s_sub3_c) * (IV(1) - ds3_m_iv / IV(2))
        e3_c_hi = IV(2) * ecoeff3_iv * c2_c * exp_iv(IV(0) - gamma_lo_iv)
        sl3_c_lo = m3_c_lo - e3_c_hi
        assert sl3_c_lo.lo > Decimal('3.5')
        w3_exp_iv = (ln_iv(IV(2)) * IV.frac(125506, 100000)) / (rho0_3_iv * lmin3_iv)
        assert w3_exp_iv.hi < Decimal('0.051')
        cor15_report[v_key] = {
            'kappa_3': kappa3_c,
            's_asymptotic_numerator': s_sub3_c,
            'L_min': lmin3_s,
            'u0_at_L_min_lower': fmt_lo(u0_3_min),
            'rho_0_lower': fmt_lo(rho0_3_iv),
            'eps_max_at_L_min_upper': fmt_hi(eps3_m_iv),
            'slope_L3_coeff_lower': fmt_lo(sl3_c_lo),
            'wheel_exp_coeff_upper': fmt_hi(w3_exp_iv),
        }
    # Tier 3: Sub-exponential 425 * exp(-sqrt(ell)/2) (published Table 1 comparison: 570) via FKS23 Corollary 22(3)
    a_fks_iv = IV.frac(8476, 10000)
    c_fks_iv = IV.frac(92211, 10000)
    c_exp_iv = IV.frac(1, 2)
    diff_a_iv = a_fks_iv - c_exp_iv
    thresh_sq_iv = IV(2) / diff_a_iv
    for v_key, kexp_c, s_sube_c, c2_c, lmine_s in [
        ('v250_subexp_kappa_700', 700, 699, IV(150), '497.84'),
    ]:
        lmine_iv = IV(Decimal(lmine_s))
        sq_le_iv = lmine_iv.sqrt()
        assert ((IV(2) * ln_any_iv(IV(100 * kexp_c))) - sq_le_iv).lo > Decimal('0.0001')
        assert (sq_le_iv - thresh_sq_iv).lo > Decimal('15.5')
        delta_w_iv = IV(1) / (IV(1) + (IV(1) - IV(1) / sq_le_iv).sqrt())
        assert delta_w_iv.hi < Decimal('0.5061')
        w2_exp_max_iv = sq_le_iv * sq_le_iv * exp_iv(IV(0) - diff_a_iv * sq_le_iv)
        coeff_sq2_iv = c_fks_iv / sq_le_iv + exp_iv(a_fks_iv * delta_w_iv) * (
            c_fks_iv / sq_le_iv + (IV(2) * c_fks_iv / a_fks_iv) * (
                IV(1) + IV(2) / (a_fks_iv * sq_le_iv) + IV(2) / (a_fks_iv * a_fks_iv * sq_le_iv * sq_le_iv)
            )
        )
        ratio_err_iv = coeff_sq2_iv * w2_exp_max_iv + IV(Decimal('1e-18'))
        ye_max_iv = ratio_err_iv * exp_iv(IV(0) - c_exp_iv * sq_le_iv)
        ecoeffe_iv = ratio_err_iv * exp_iv(ye_max_iv)
        epse_m_iv = ecoeffe_iv * exp_iv(IV(0) - c_exp_iv * sq_le_iv)
        assert epse_m_iv.hi < Decimal('0.0005')
        dse_m_iv = IV(s_sube_c) * exp_iv(IV(0) - c_exp_iv * sq_le_iv)
        assert dse_m_iv.hi < Decimal('0.011')
        se_hi_iv = IV(2) + dse_m_iv
        me_c_lo = (IV(4) / se_hi_iv) * IV(s_sube_c) * (IV(1) - dse_m_iv / IV(2))
        ee_c_hi = IV(2) * ecoeffe_iv * c2_c * exp_iv(IV(0) - gamma_lo_iv)
        sle_c_lo = me_c_lo - ee_c_hi
        assert sle_c_lo.lo > Decimal('6.4')
        we_exp_iv = (ln_iv(IV(2)) * IV.frac(125506, 100000) * exp_iv(IV(0) - sq_le_iv / IV(2))) / (lmine_iv - sq_le_iv)
        assert we_exp_iv.hi < Decimal('1e-7')
        cor15_report[v_key] = {
            'kappa_exp': kexp_c,
            's_asymptotic_numerator': s_sube_c,
            'L_min': lmine_s,
            'sqrt_L_min_lower': fmt_lo(sq_le_iv),
            'eps_max_at_L_min_upper': fmt_hi(epse_m_iv),
            'slope_exp_coeff_lower': fmt_lo(sle_c_lo),
            'wheel_exp_coeff_upper': fmt_hi(we_exp_iv),
        }

    # Tier 4 (V2.50): Explicit ZF(theta) closed-form C_ZF(theta, eta) at conservative BJS25 Table 1 envelope C_2 = 150 (B = 171):
    zf_factor_171_iv = (IV(2) * IV(150) * exp_iv(IV(0) - gamma_lo_iv) * IV.frac(20004, 10000)) / IV.frac(198009, 100000)
    assert zf_factor_171_iv.hi < Decimal(171)
    zf_benchmarks = []
    for zf_lbl, d0_n, d0_d, b_mult, cb_val, kap_val, target_cap in [
        ('pass19_zf_7_8_eta_1_50_B171', 21, 400, 171, 4556, 27491, 504623),
        ('pass19_zf_7_8_eta_1_125_B171', 117, 2000, 171, 53277, 293330, 4887393),
        ('v6_bridged_zf_7_8_eta_1_125_B171', 117, 2000, 171, 6597, 40766, 679238),
        ('v6_bridged_zf_1_2_eta_1_100_B171_uncond_RH', 49, 200, 171, 3005, 13963, 76853),
    ]:
        d0_iv = IV.frac(d0_n, d0_d)
        kap_iv = IV(kap_val)
        val_zf_iv = (IV(1) + d0_iv) * (IV.frac(86995, 100000) * kap_iv + IV(b_mult * cb_val) * exp_iv((IV(0) - d0_iv) * ln_any_iv(kap_iv)))
        assert val_zf_iv.hi <= Decimal(target_cap), f'ZF cap check failed for {zf_lbl}: {val_zf_iv.hi}'
        zf_benchmarks.append((zf_lbl, target_cap, fmt_hi(val_zf_iv)))
    cor15_report['explicit_ZF_theta_v250'] = {
        'closed_form_B_C2_150_upper': fmt_hi(zf_factor_171_iv),
        'verified_benchmarks': zf_benchmarks,
    }

    # Corollary 1.6 (V2.45: Zero-scan h(x) Oppermann sqf-P_2 / P_3 / rough-P_4 with 23/40 & zero-exception c in {3,4} rough Mills):
    # 1. Verify {5, 7, 11, 13, 17, 23} close 2 <= N <= 4 for 23/40 Oppermann rough-P_4:
    for n_opp, w1_p, w2_p in [(2, 5, 7), (3, 11, 13), (4, 17, 23)]:
        assert n_opp * n_opp < w1_p < n_opp * (n_opp + 1) < w2_p < (n_opp + 1) * (n_opp + 1)
        z_2340 = IV.frac(23, 40) * pow_iv(IV(n_opp), IV.frac(20, 41)) * pow_iv(ln_any_iv(IV(n_opp)), IV.frac(10, 41))
        assert (w1_p ** 5) > ((n_opp + 1) ** 2) and IV(w1_p).lo > z_2340.hi
    # 2. Verify U_h(x) / (N_min(x) - 1) <= 6/43 < 1 across 3 <= x <= 434 using 1-shot monotone check at N_cap = (43 * U_h(x)) // 6 + 1:
    # Since z_N is strictly increasing in N >= 5, U_h(x) / (N_min(x) - 1) <= 6/43 iff N_min(x) >= ceil(43 * U_h(x) / 6) + 1 iff z_{floor(43 * U_h(x) / 6)} < p_x!
    # At x = 3 (p_3 = 5, U_h(3) = 6): check z_43 < 5 <= z_44, giving exact N_min(3) = 44 and ratio 6 / 43!
    z_43 = IV.frac(23, 40) * exp_iv(IV.frac(20, 41) * ln_any_iv(IV(43))) * pow_iv(ln_any_iv(IV(43)), IV.frac(10, 41))
    assert (44 ** 2 < 5 ** 5) and (z_43.hi < Decimal(5)) and (45 ** 2 < 5 ** 5)
    z_44 = IV.frac(23, 40) * exp_iv(IV.frac(20, 41) * ln_any_iv(IV(44))) * pow_iv(ln_any_iv(IV(44)), IV.frac(10, 41))
    assert z_44.lo > Decimal(5)
    max_dag_opp_ratio = Fraction(6, 43)
    for x_d in range(4, 435):
        px_d = primes_120k[x_d - 1]
        n_test = (43 * h_bounds[x_d]) // 6
        z_nt = IV.frac(23, 40) * exp_iv(IV.frac(20, 41) * ln_any_iv(IV(n_test))) * pow_iv(ln_any_iv(IV(n_test)), IV.frac(10, 41))
        assert ((n_test + 1) ** 2 < px_d ** 5) and (z_nt.hi < Decimal(px_d)), f"DAG 6/43 check failed at x={x_d}" 
    # 3. Analytic x >= 435 (z_N >= 3,037 => N >= 10,646,184) for 23/40:
    n_435_lo = 10646184
    z_check_prev = IV.frac(23, 40) * exp_iv(IV.frac(20, 41) * ln_any_iv(IV(n_435_lo - 1))) * pow_iv(ln_any_iv(IV(n_435_lo - 1)), IV.frac(10, 41))
    assert z_check_prev.hi < Decimal(3037)
    ln_n435_iv = ln_any_iv(IV(n_435_lo))
    shift_435_iv = IV.frac(10, 41) * ln_any_iv(ln_n435_iv) + ln_any_iv(IV.frac(23, 40))
    assert shift_435_iv.lo > Decimal('0.12')
    opp_2340_iv = IV.frac(217, 100) * pow_iv(IV.frac(23, 40), IV.frac(41, 20)) * ((IV(41) / IV(20)).sqrt()) * (IV(n_435_lo) / IV(n_435_lo - 1))
    assert opp_2340_iv.hi < Decimal('0.9993')
    # 4. Unbroken squarefree-P_2 (2 <= N <= 73,772) and P_3 (2 <= N <= 9,223,368) from published h(64)=1,106 + DAG U_h(2..434) ONLY:
    assert h_bounds[70] == 3250 and h_bounds[100] == 6924 and h_bounds[273] == 62784 and h_bounds[434] == 175544
    cov_sqf_n = 3
    for k_d in range(2, 274):
        pk1_d = primes_120k[k_d]
        assert h_bounds[k_d] % 2 == 0
        st_lo = h_bounds[k_d]
        assert st_lo <= cov_sqf_n + 1
        cov_sqf_n = max(cov_sqf_n, math.isqrt(pk1_d ** 3) - 1)
    assert cov_sqf_n == 73772
    cov_p3_n = 3
    for k_d in range(2, 435):
        pk1_d = primes_120k[k_d]
        assert h_bounds[k_d] % 2 == 0
        st_lo = h_bounds[k_d]
        assert st_lo <= cov_p3_n + 1
        cov_p3_n = max(cov_p3_n, pk1_d ** 2 - 1)
    assert cov_p3_n == 9223368
    # 5. Mills zero-exception DAG verification (m >= 2 at c in {3, 4}; m >= 5 at c = 2 + {5,7},{11,13},{17,19} on 2 <= m <= 4):
    for c_m, r_m, m_start in [(2, 5, 5), (3, 4, 2), (4, 3, 2)]:
        for x_d in range(2, 435):
            px1_d = primes_120k[x_d]
            # Least m >= m_start with (m+1)^c >= p_x^r (for x_d >= 3) or m_start (for x_d == 2):
            if x_d == 2:
                m_lo = m_start
            else:
                px_d = primes_120k[x_d - 1]
                # integer root search for (m_lo + 1)^c >= px_d^r:
                target_pw = px_d ** r_m
                lo_v, hi_v = m_start, 10 ** 9
                while lo_v < hi_v:
                    mid_v = (lo_v + hi_v) // 2
                    if (mid_v + 1) ** c_m >= target_pw:
                        hi_v = mid_v
                    else:
                        lo_v = mid_v + 1
                m_lo = lo_v
            half_len = ((m_lo + 1) ** c_m - (m_lo ** c_m) - 2) // 2
            uh_eff = 4 if x_d == 2 else h_bounds[x_d]
            assert uh_eff <= half_len, f'Mills DAG half-block failed at c={c_m}, x={x_d}'
    m6_iv = IV(6)
    mills_c3_ratio = (IV.frac(759, 1000) * pow_iv(m6_iv + IV(1), IV.frac(123, 80))) / IV(((7 ** 3 - 6 ** 3 - 2) // 2))
    mills_c4_ratio = (IV.frac(759, 1000) * pow_iv(m6_iv + IV(1), IV.frac(41, 15))) / IV(((7 ** 4 - 6 ** 4 - 2) // 2))
    assert mills_c3_ratio.hi < Decimal('0.245') and mills_c4_ratio.hi < Decimal('0.282')
    # 6. Shifted prime-band avoidance j(M_{X,Y}) <= H(K(Y)) via Wheeled BT Pass 49 + EulerCell v6 shifts:
    xi1_bt_iv = IV.frac(5, 2) - ln_any_iv(IV(5))
    c2_bt_iv = IV.frac(8, 3) - IV(2) * ln_any_iv(IV(2))
    c3_bt_iv = IV(2) - ln_any_iv(IV(2))
    c5_bt_1_12_iv = c3_bt_iv
    c5_bt_12_50_iv = IV.frac(463, 200)
    c50_bt_iv = IV.frac(24225, 10000)
    c14_bt_iv = IV.frac(2435468, 1000000)   # +2.435468 on [1.5e14, 4e14) u (10^48, inf) (Pass 49)
    c4e14_bt_iv = IV.frac(2439, 1000)       # +2.439 on [4e14, 10^16) (v6 V5LongBTExport.far_low)
    c1e16_bt_iv = IV.frac(24399, 10000)     # +2.4399 on [10^16, 10^48] (v6 V5LongBTExport.far_mid)
    c13_eff_iv = IV.frac(16, 3) - IV(4) * ln_any_iv(IV(2))
    assert xi1_bt_iv.lo > Decimal('0.89056208') and c2_bt_iv.lo > Decimal('1.2803723') and c3_bt_iv.lo > Decimal('1.3068528')
    assert c50_bt_iv.lo < c14_bt_iv.lo < c4e14_bt_iv.lo < c1e16_bt_iv.lo and c13_eff_iv.lo > Decimal('2.560744')
    for y_chk in range(2, 51):
        c_sh = c5_bt_1_12_iv if y_chk <= 12 else c5_bt_12_50_iv
        k_lim = int((IV(2 * y_chk) / (ln_any_iv(IV(y_chk)) + c_sh)).lo)
        mx_p_cnt = max(sum(1 for p_v in primes_120k if x_s < p_v <= x_s + y_chk) for x_s in range(5, 300))
        assert mx_p_cnt <= k_lim
    shifted_band_report = {}
    for sb_key, s_n, s_d, th_n, th_d, c_idx_an_s, c_idx_pub_s, sb_fp_s, sb_pub_s in [
        ('theta32_41_20', 41, 20, 3, 2, schedule_reports_32['41/20']['analytic_index_published_x_ge_435_upper'], '2.63', '10.88', '10.90'),
        ('theta32_201_100', 201, 100, 3, 2, schedule_reports_32['201/100']['analytic_index_published_x_ge_435_upper'], '9.24', '37.18', '37.25'),
        ('theta74_41_20', 41, 20, 7, 4, schedule_reports_74['41/20']['analytic_index74_published_x_ge_435_upper'], '17.50', '72.45', '72.50'),
        ('theta74_201_100', 201, 100, 7, 4, schedule_reports_74['201/100']['analytic_index74_published_x_ge_435_upper'], '73.31', '295.20', '295.35'),
    ]:
        s_sb = IV.frac(s_n, s_d)
        thm1_sb = IV.frac(th_n - th_d, th_d)
        p2_sb = pow_iv(IV(2), s_sb)
        prod_fp = p2_sb * IV(Decimal(c_idx_an_s))
        prod_pub = p2_sb * IV(Decimal(c_idx_pub_s))
        sb_fp_dec = Decimal(sb_fp_s)
        sb_pub_dec = Decimal(sb_pub_s)
        assert prod_fp.hi < sb_fp_dec and prod_pub.hi < sb_pub_dec
        rhs_y1 = IV(sb_fp_dec) / pow_iv(xi1_bt_iv, thm1_sb)
        rhs_y1_x5 = IV(sb_fp_dec) / pow_iv(c3_bt_iv, thm1_sb)
        rhs_y2 = IV(sb_fp_dec) * pow_iv(IV(2), s_sb) / pow_iv(ln_any_iv(IV(2)) + c3_bt_iv, thm1_sb)
        rhs_y50 = IV(sb_fp_dec) * pow_iv(IV(50), s_sb) / pow_iv(ln_any_iv(IV(50)) + c1e16_bt_iv, thm1_sb)
        assert rhs_y1.lo > Decimal(4) and rhs_y1_x5.lo > Decimal('9.5') and rhs_y2.lo > Decimal('31.8') and rhs_y50.lo > Decimal(H_bounds[15])
        shifted_band_report[sb_key] = {
            'two_pow_s_times_C_idx_first_party_upper': fmt_hi(prod_fp),
            'stated_first_party_all_X_ge_0_Y_gt_1': sb_fp_s,
            'stated_published_table1_comparison': sb_pub_s,
            'rhs_lower_at_Y1_plus': fmt_lo(rhs_y1),
            'rhs_lower_at_Y2_plus': fmt_lo(rhs_y2),
        }
    # 7. Cross-check all 13 Weeks (2026, hexagonmath:2610.00660v1 + H74..H76) CONSTRUCTIVE CRT LOWER BOUNDS ONLY (>=) against DAG U_h(x):
    wee26_crt_lower_bounds = {
        65: 1134, 66: 1160, 67: 1192, 68: 1216, 69: 1248, 70: 1274, 71: 1298,
        74: 1386, 75: 1418, 76: 1444, 100: 2054, 150: 3558, 200: 5172,
    }
    for x_w, l_crt_w in wee26_crt_lower_bounds.items():
        assert 2 * primes_120k[x_w - 2] <= l_crt_w <= h_bounds[x_w]
    assert 1524 < wee26_crt_lower_bounds[100]
    cor16_report = {
        'shifted_prime_band_xi1_star_lower': fmt_lo(xi1_bt_iv),
        'shifted_prime_band_small_Y_shifts': ['8/3 - 2 log 2 (X>=2)', '2 - log 2 (X>=3)', '2.315 on (12,50] (X>=5)', '>= 16/3 - 4 log 2 on (13,2260] (X>=13)'],
        'shifted_prime_band_large_Y_shifts_v245': '2.435468 on [1.5e14,4e14) u (10^48,inf), 2.439 on [4e14,10^16), 2.4399 on [10^16,10^48]',
        'zeta_v6_B1_enclosure': ['0.261497205362', '0.261497214631'],
        'zeta_v6_harmonic_tail_cap': '1.957185e-8',
        'pass153_bjs_n33_sound_cent': '70/100',
        'shifted_prime_band_bounds': shifted_band_report,
        'primorial_crt_lower_bounds_only_checked': {
            'published_h64_exact': 1106,
            'constructive_crt_lower_bounds_13_boards': wee26_crt_lower_bounds,
            'dag_U_h_70_76_100_150_200': [h_bounds[70], h_bounds[76], h_bounds[100], h_bounds[150], h_bounds[200]],
        },
        'oppermann_sqf_P2_unbroken_N_range_via_DAG': '2..73772',
        'oppermann_P3_unbroken_N_range_via_DAG': '2..9223368',
        'oppermann_z2340_zero_scan_dag_max_ratio': f'{max_dag_opp_ratio.numerator}/{max_dag_opp_ratio.denominator}',
        'oppermann_z2340_analytic_ratio_upper': fmt_hi(opp_2340_iv),
        'mills_c3_c4_finite_exceptions': 0,
        'mills_c2_finite_witnesses_m_2_to_4': ['{5,7}', '{11,13}', '{17,19}'],
        'mills_c3_half_block_ratio_at_m6_upper': fmt_hi(mills_c3_ratio),
        'mills_c4_half_block_ratio_at_m6_upper': fmt_hi(mills_c4_ratio),
    }

    # Cross-audit all 434 finite bounds and transcendental-free integer envelopes (Lemma 4.1):
    first_434 = primes_120k[:434]
    assert pow_iv(IV(2), IV.frac(-6, 5)).hi < Decimal('0.4353')
    assert (IV(1) / (IV(2) * IV(2).sqrt())).hi < Decimal('0.3536')
    for x in range(1, 435):
        px = first_434[x - 1]
        px_iv = IV(px)
        ln_px1 = ln_iv(IV(px + 1))
        sq_ln_px1 = ln_px1.sqrt()
        ln34_px1 = sq_ln_px1 * ln_px1.qrt()
        x_iv = IV(x)
        ln_xp2 = ln_iv(IV(x + 2))
        uh_iv = IV(h_bounds[x])
        uH_cert = H_bounds[x]
        tight_H_int = {1: 2, 2: 4, 3: 8, 4: 16}.get(x, uH_cert)
        uH_tight = IV(tight_H_int)
        assert 64 * (tight_H_int ** 5) <= (px ** 11)
        assert ((1000 * tight_H_int) ** 20) <= (759 ** 20) * (px ** 41)
        assert 8 * (tight_H_int ** 2) <= (px ** 5)
        assert (tight_H_int ** 5) <= 32 * (x ** 11)
        if x >= 5:
            assert (uH_cert ** 2) <= 4 * (x ** 5)
            assert ((1000 * uH_cert) ** 20) <= (759 ** 20) * (px ** 41)
            assert (9 ** 5) * ((px + 1) ** 5) * ((100 * uH_cert) ** 20) <= (16 ** 5) * (62 ** 20) * (px ** 44)
        if x >= 7:
            assert 1024 * (uH_cert ** 5) <= (px ** 11)
            assert ((1000 * uH_cert) ** 5) <= (244 ** 5) * (px ** 11)
            assert 9 * (px + 1) * ((1000 * uH_cert) ** 4) <= 16 * (186 ** 4) * (px ** 10)
        for label, s_frac, clog_st, _, cpln_st, _, cidx_st, _, _ in schedules_32:
            s_iv = IV.frac(s_frac.numerator, s_frac.denominator)
            p_pow = pow_iv(px_iv, s_iv)
            idx_pow = pow_iv(x_iv, s_iv) * pow_iv(ln_xp2, s_iv - IV.frac(1, 2))
            if label == '5/2':
                assert (uH_tight * sq_ln_px1 / p_pow).hi < Decimal('0.371')
                if x >= 5:
                    assert (uH_tight / p_pow).hi < Decimal('0.160')
                if x >= 7:
                    assert (uH_tight / p_pow).hi <= Decimal('0.125')
                    assert (uH_tight * sq_ln_px1 / p_pow).hi < clog_st
            elif label == '11/5':
                assert (uH_tight * sq_ln_px1 / p_pow).hi < clog_st
                if x >= 7:
                    assert (uH_tight / p_pow).hi < cpln_st
            else:
                assert (uh_iv * sq_ln_px1 / p_pow).hi < clog_st
                assert (uH_tight * sq_ln_px1 / p_pow).hi < clog_st
                assert (uh_iv / p_pow).hi < cpln_st
                assert (uH_tight / p_pow).hi < cpln_st
            assert (uh_iv / idx_pow).hi < cidx_st
            assert (uH_tight / idx_pow).hi < cidx_st
            if label == '11/5' and x >= 2:
                assert (uH_tight / idx_pow).hi < Decimal('0.74')
            if label == '5/2' and x >= 2:
                assert (uH_tight / idx_pow).hi < Decimal('0.37')
        for label, s_frac, _ in schedules_74:
            s_iv = IV.frac(s_frac.numerator, s_frac.denominator)
            p_pow = pow_iv(px_iv, s_iv)
            idx74_pow = pow_iv(x_iv, s_iv) * pow_iv(ln_xp2, s_iv - IV.frac(3, 4))
            assert (uH_tight * ln34_px1 / p_pow).hi < Decimal('3.0')
            assert (uH_tight / idx74_pow).hi < Decimal('2.0')
    assert (171 ** 10) * (7379 ** 17) > (200 ** 10) * (6720 ** 17)
    assert (166 * (7379 ** 2)) > (200 * (6720 ** 2))
    assert (8 ** 17) > (4 ** 10) * (3 ** 17)
    assert 80 * (371 ** 2) > 11 * (1000 ** 2)
    assert (64 ** 4) * 1024 < (50 ** 4) * (7 ** 5)
    assert (6 ** 4) * (3 ** 5) < (2 ** 4) * (8 ** 5)

    # Outward-rounded verification of theta = 1 fallback bounds (published IJNT/v6 primary & v4 fallback):
    k1_unif_iv = IV.frac(8845697, 100000000)
    theta1_stated_v6 = {'41/20': Decimal('2.432'), '101/50': Decimal('5.100'), '201/100': Decimal('8.880'), '11/5': Decimal('0.693')}
    theta1_stated_v4 = {'41/20': Decimal('3.285'), '101/50': Decimal('5.366'), '201/100': Decimal('8.676'), '11/5': Decimal('0.936')}
    theta1_fallback_report = {}
    for label, s_frac, _, _, _, _, _, _, rows in schedules_32:
        if label not in theta1_stated_v6:
            continue
        s_star = IV.frac(s_frac.numerator, s_frac.denominator)
        max_p1_v, max_p1_c = Decimal(0), Decimal(0)
        for pos, (r_idx, sk_frac) in enumerate(rows):
            tk, _, epsk, c2c, c2v = rungs[r_idx]
            sk = IV.frac(sk_frac.numerator, sk_frac.denominator)
            tnext = None if pos == len(rows) - 1 else rungs[rows[pos + 1][0]][0]
            t_iv = IV(tk)
            z_iv = t_iv + IV(1)
            ln_z = ln_iv(z_iv)
            ec = IV(1) - IV(1) / (IV(2) * ln_z * ln_z)
            t_s = pow_iv(t_iv, sk)
            vals_t1 = []
            for c2_iv in (c2v, c2c):
                sl = (IV(4) / sk) * ln_iv(sk - IV(1)) - IV(2) * epsk * c2_iv * exp_iv(IV(2) - sk - gamma_lo_iv)
                a1 = (k1_unif_iv * exp_iv(IV(2) - sk) * pow_iv(IV(1) + IV(1) / t_iv, sk)) / (sk * sl * ec)
                vs = (sl * ec) / ln_z
                lz = IV.frac(8, 5) / z_iv
                p_w30 = IV.frac(56, 15) * a1 + IV(1) / t_s
                p_sub = (IV.frac(32, 15) * a1 + IV.frac(32, 5) / (t_s * vs)) * (vs / (vs - lz)) + IV(1) / t_s
                p1 = IV(min(p_w30.lo, p_sub.lo), max(p_w30.hi, p_sub.hi))
                if tnext is not None:
                    p1 = p1 * pow_iv(IV(tnext), sk - s_star)
                vals_t1.append(p1.hi)
            max_p1_v = max(max_p1_v, vals_t1[0])
            max_p1_c = max(max_p1_c, vals_t1[1])
        assert max_p1_v < theta1_stated_v6[label], (label, max_p1_v)
        theta1_fallback_report[label] = {
            'analytic_C_plain_theta1_published_upper': str(CTX_HI.quantize(max_p1_v, Decimal('1e-8'))),
            'stated_C_plain_theta1_published_all_x_ge_1': str(theta1_stated_v6[label]),
            'analytic_C_plain_theta1_v4_upper': str(CTX_HI.quantize(max_p1_c, Decimal('1e-8'))),
            'stated_C_plain_theta1_v4_all_x_ge_1': str(theta1_stated_v4[label]),
        }
    ln_435 = ln_iv(IV(435))
    g_435 = (ln_iv(ln_435) - IV.frac(1, 2)) / ln_435
    u_peak_ln = IV.frac(22, 3)
    pow25_t1_v = IV(Decimal(theta1_fallback_report['11/5']['analytic_C_plain_theta1_published_upper'])) * pow_iv(IV(1) + g_435, IV.frac(11, 5)) * (pow_iv(u_peak_ln, IV.frac(11, 5)) / exp_iv(IV.frac(3, 10) * u_peak_ln)) * pow_iv(IV(1) + IV.frac(2, 435), IV.frac(3, 10))
    pow25_t1_c = IV(Decimal(theta1_fallback_report['11/5']['analytic_C_plain_theta1_v4_upper'])) * pow_iv(IV(1) + g_435, IV.frac(11, 5)) * (pow_iv(u_peak_ln, IV.frac(11, 5)) / exp_iv(IV.frac(3, 10) * u_peak_ln)) * pow_iv(IV(1) + IV.frac(2, 435), IV.frac(3, 10))
    assert pow25_t1_v.hi < Decimal('9.45')
    theta1_fallback_report['pure_power_5_over_2'] = {
        'analytic_first_party_x_ge_435_upper': fmt_hi(pow25_t1_v),
        'stated_first_party_all_m_ge_2': '9.45',
        'analytic_published_table1_x_ge_435_upper': fmt_hi(pow25_t1_c),
        'stated_published_table1_all_m_ge_2': '12.76',
    }

    return {
        'version': 'V2.50',
        'v4_fallback_brackets_retired': True,
        'ieee754_floats_used': False,
        'ambient_nearest_rounding_trapped': True,
        'gamma_and_codd': gamma_report,
        'li_3037_first_principles_check': {
            'li2_lower': fmt_lo(li2_lo),
            'li_3037_lower': fmt_lo(li_3037_lo),
            'li3_3037_upper': fmt_hi(li3_3037_hi),
        },
        'mertens_9_rung_ladder': mertens_report,
        'theta1_pass51_support_majorant': theta1_report,
        'theta1_fallback_bounds': theta1_fallback_report,
        'theta32_upgraded_support_majorant': theta32_report,
        'theta74_tilted_support_majorant': theta74_report,
        'schedules_theta32': schedule_reports_32,
        'schedules_theta74': schedule_reports_74,
        'pure_power_bounds': {
            'sharp_cubic_published_x_ge_435_upper': fmt_hi(cubic_435_v),
            'sharp_cubic_v4_x_ge_435_upper': fmt_hi(cubic_435_c),
            'fractional_5_over_2_published_x_ge_435_upper': str(CTX_HI.quantize(pow25_v, Decimal('1e-8'))),
            'fractional_5_over_2_v4_x_ge_435_upper': str(CTX_HI.quantize(pow25_c, Decimal('1e-8'))),
            'fractional_9_over_4_published_x_ge_435_upper': str(CTX_HI.quantize(pow94_v, Decimal('1e-8'))),
            'fractional_9_over_4_v4_x_ge_435_upper': str(CTX_HI.quantize(pow94_c, Decimal('1e-8'))),
            'fractional_11_over_5_published_x_ge_435_upper': str(CTX_HI.quantize(pow115_v, Decimal('1e-8'))),
            'fractional_11_over_5_v4_x_ge_435_upper': str(CTX_HI.quantize(pow115_c, Decimal('1e-8'))),
        },
        'corollary_1_5_variable_exponent': cor15_report,
        'corollary_1_6_short_intervals_and_mills': cor16_report,
        'audit_seconds': str(CTX28_HI.quantize(CTX28_HI.divide(Decimal(time.perf_counter_ns() - t_start_ns), Decimal(10 ** 9)), Decimal('1e-4'))),
    }


if __name__ == '__main__':
    cert = json.loads((BASE / 'certificates/upper_bounds_1_to_434.json').read_text())
    hb = {r['x']: r['h_upper_bound'] for r in cert['roots']}
    Hb = {r['x']: r['H_upper_bound'] for r in cert['roots']}
    print(json.dumps(audit_all(hb, Hb), indent=2))
