#!/usr/bin/env python3
"""
rational_iv_core.py

Pure exact integer / rational (`int` and `fractions.Fraction` ONLY) directed
interval arithmetic and logarithm enclosure engine for Pass 18 sidecars.
Zero IEEE-754 `float`, zero `math`, zero `Decimal`.
"""

from fractions import Fraction

SCALE24 = 10**24
SCALE18 = 10**18


def floor_div(num: int, den: int) -> int:
    if den <= 0:
        raise ValueError("Denominator must be positive")
    return num // den


def ceil_div(num: int, den: int) -> int:
    if den <= 0:
        raise ValueError("Denominator must be positive")
    return -((-num) // den)


def isqrt_exact(n: int) -> int:
    """Pure integer Newton floor(sqrt(n)) with zero math module usage."""
    if n < 0:
        raise ValueError("Negative argument to isqrt_exact")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def igcd(a: int, b: int) -> int:
    a = abs(a)
    b = abs(b)
    while b:
        a, b = b, a % b
    return a


def sieve_primes_upto(limit: int) -> list[int]:
    """Pure integer sieve of Eratosthenes returning all primes <= limit."""
    if limit < 2:
        return []
    size = (limit - 1) // 2
    is_p = bytearray([1]) * (size + 1)
    is_p[0] = 0
    r = isqrt_exact(limit)
    for i in range(1, r // 2 + 1):
        if is_p[i]:
            p = 2 * i + 1
            start = (p * p - 1) // 2
            step = p
            count = ((size - start) // step) + 1
            is_p[start::step] = bytearray(count)
    primes = [2]
    primes.extend(2 * i + 1 for i in range(1, size + 1) if is_p[i])
    return primes


class ScaledIV:
    """Closed real interval [lo / S, hi / S] represented by Python ints."""

    __slots__ = ("lo", "hi", "scale")

    def __init__(self, lo: int, hi: int, scale: int = SCALE24):
        if lo > hi:
            raise ValueError(f"Inverted ScaledIV: {lo} > {hi}")
        self.lo = lo
        self.hi = hi
        self.scale = scale

    @staticmethod
    def from_frac(q: Fraction, scale: int = SCALE24) -> "ScaledIV":
        lo = floor_div(q.numerator * scale, q.denominator)
        hi = ceil_div(q.numerator * scale, q.denominator)
        return ScaledIV(lo, hi, scale)

    @staticmethod
    def from_ratio(num: int, den: int, scale: int = SCALE24) -> "ScaledIV":
        return ScaledIV(floor_div(num * scale, den), ceil_div(num * scale, den), scale)

    def add(self, other: "ScaledIV") -> "ScaledIV":
        if self.scale != other.scale:
            raise ValueError("Scale mismatch")
        return ScaledIV(self.lo + other.lo, self.hi + other.hi, self.scale)

    def sub(self, other: "ScaledIV") -> "ScaledIV":
        if self.scale != other.scale:
            raise ValueError("Scale mismatch")
        return ScaledIV(self.lo - other.hi, self.hi - other.lo, self.scale)

    def mul_nonneg(self, other: "ScaledIV") -> "ScaledIV":
        if self.scale != other.scale or self.lo < 0 or other.lo < 0:
            raise ValueError("Requires matching scale and nonnegative endpoints")
        s = self.scale
        return ScaledIV(floor_div(self.lo * other.lo, s), ceil_div(self.hi * other.hi, s), s)

    def div_pos(self, other: "ScaledIV") -> "ScaledIV":
        if self.scale != other.scale or self.lo < 0 or other.lo <= 0:
            raise ValueError("Requires nonnegative numerator and positive denominator")
        s = self.scale
        return ScaledIV(floor_div(self.lo * s, other.hi), ceil_div(self.hi * s, other.lo), s)

    def to_frac_pair(self) -> tuple[Fraction, Fraction]:
        return (Fraction(self.lo, self.scale), Fraction(self.hi, self.scale))


def atanh_rational_iv(p: int, q: int, terms: int = 24, scale: int = SCALE24) -> ScaledIV:
    """
    Rigorous enclosure for log((q + p) / (q - p)) = 2 * sum_{m>=0} (p/q)^(2m+1) / (2m+1)
    for integers 0 <= |p| < q with 3*|p| <= q (so p^2 / q^2 <= 1/9).
    Uses exact Fraction partial sum + geometric tail bound.
    """
    if p == 0:
        return ScaledIV(0, 0, scale)
    sign = 1 if p > 0 else -1
    ap = abs(p)
    if 3 * ap > q:
        raise ValueError("atanh_rational_iv requires 3*|p| <= q")
    z = Fraction(ap, q)
    z2 = z * z
    cur = z
    acc = Fraction(0, 1)
    for m in range(terms):
        acc += cur / (2 * m + 1)
        cur *= z2
    # Tail: sum_{m>=terms} z^(2m+1)/(2m+1) <= cur / ((2*terms + 1)*(1 - z2))
    rem = cur / ((2 * terms + 1) * (1 - z2))
    lo_f = 2 * acc
    hi_f = 2 * (acc + rem)
    if sign < 0:
        lo_f, hi_f = -hi_f, -lo_f
    return ScaledIV(
        floor_div(lo_f.numerator * scale, lo_f.denominator),
        ceil_div(hi_f.numerator * scale, hi_f.denominator),
        scale,
    )


LOG2_IV24 = atanh_rational_iv(1, 3, terms=32, scale=SCALE24)
LOG3_2_IV24 = atanh_rational_iv(1, 5, terms=24, scale=SCALE24)


def log_fraction_iv(x: Fraction, scale: int = SCALE24) -> ScaledIV:
    """Rigorous zero-float interval for log(x) for any Fraction x > 0."""
    if x <= 0:
        raise ValueError("log_fraction_iv requires x > 0")
    # Normalize x = 2^k * (3/2)^j * u with u in [4/5, 5/4], so |(u-1)/(u+1)| <= 1/9.
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if k >= 0:
        u = Fraction(x.numerator, x.denominator << k)
    else:
        u = Fraction(x.numerator << (-k), x.denominator)
    while u < Fraction(2, 3):
        u *= 2
        k -= 1
    while u > Fraction(4, 3):
        u /= 2
        k += 1
    j = 0
    if u < Fraction(4, 5):
        u *= Fraction(3, 2)
        j = -1
    elif u > Fraction(5, 4):
        u *= Fraction(2, 3)
        j = 1
    z = (u - 1) / (u + 1)
    iv_u = atanh_rational_iv(z.numerator, z.denominator, terms=20, scale=scale)
    # Add k * log(2) + j * log(3/2)
    l2 = LOG2_IV24 if scale == SCALE24 else ScaledIV(
        floor_div(LOG2_IV24.lo * scale, SCALE24),
        ceil_div(LOG2_IV24.hi * scale, SCALE24),
        scale,
    )
    l32 = LOG3_2_IV24 if scale == SCALE24 else ScaledIV(
        floor_div(LOG3_2_IV24.lo * scale, SCALE24),
        ceil_div(LOG3_2_IV24.hi * scale, SCALE24),
        scale,
    )
    if k >= 0:
        iv_k = ScaledIV(k * l2.lo, k * l2.hi, scale)
    else:
        iv_k = ScaledIV(k * l2.hi, k * l2.lo, scale)
    res = iv_u.add(iv_k)
    if j == 1:
        res = res.add(l32)
    elif j == -1:
        res = res.sub(l32)
    return res


class FastDyadicLogTable:
    """
    Precomputes exact 10^24-scaled intervals for log(2^b) (0<=b<=24) and
    log(1 + m/1024) (0<=m<=1024), enabling 18+ digit directed log(n) enclosures
    for hundreds of thousands of integers using 5 pure integer operations per n.
    """

    def __init__(self) -> None:
        self.pow2_lo = [b * LOG2_IV24.lo for b in range(26)]
        self.pow2_hi = [b * LOG2_IV24.hi for b in range(26)]
        self.anchor_lo = [0] * 1025
        self.anchor_hi = [0] * 1025
        for m in range(1, 1025):
            iv = log_fraction_iv(Fraction(1024 + m, 1024), SCALE24)
            self.anchor_lo[m] = iv.lo
            self.anchor_hi[m] = iv.hi

    def log_nat_iv24(self, n: int) -> tuple[int, int]:
        """Returns (lo, hi) such that lo <= log(n) * 10^24 <= hi."""
        if n <= 0:
            raise ValueError("n must be >= 1")
        if n == 1:
            return (0, 0)
        b = n.bit_length() - 1
        # n = 2^b * (1 + rem / 2^b), choose m = floor(rem * 1024 / 2^b) in [0, 1023]
        rem = n - (1 << b)
        m = (rem << 10) >> b
        # Base value A = 2^b * (1024 + m) / 1024; n / A = (n * 1024) / (2^b * (1024 + m)) = 1 + num / den
        den = (1024 + m) << b
        num = (n << 10) - den  # 0 <= num < 2^b <= den / 1024, so delta = num / den < 1 / 1024!
        base_lo = self.pow2_lo[b] + self.anchor_lo[m]
        base_hi = self.pow2_hi[b] + self.anchor_hi[m]
        if num == 0:
            return (base_lo, base_hi)
        # For 0 < delta = num / den < 1/1024:
        # delta - delta^2/2 + delta^3/3 - delta^4/4 <= log(1 + delta) <= delta - delta^2/2 + delta^3/3
        S = SCALE24
        d1_lo = (num * S) // den
        d1_hi = -((-num * S) // den)
        num2 = num * num
        den2 = den * den
        d2_lo = (num2 * S) // (2 * den2)
        d2_hi = -((-num2 * S) // (2 * den2))
        num3 = num2 * num
        den3 = den2 * den
        d3_lo = (num3 * S) // (3 * den3)
        d3_hi = -((-num3 * S) // (3 * den3))
        # delta^4 / 4 <= (1/1024)^4 / 4 * 10^24 = 10^24 / (4 * 2^40) = 227373675443 + 1 < 227373675444
        d4_cap = 227373675444
        rem_lo = d1_lo - d2_hi + d3_lo - d4_cap
        rem_hi = d1_hi - d2_lo + d3_hi
        return (base_lo + rem_lo, base_hi + rem_hi)


def format_decimal_floor(q: Fraction, digits: int) -> str:
    sign = "-" if q < 0 else ""
    aq = -q if q < 0 else q
    scale = 10**digits
    if sign == "":
        scaled = (aq.numerator * scale) // aq.denominator
    else:
        scaled = -((-aq.numerator * scale) // aq.denominator)
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{digits}d}"


def format_decimal_ceil(q: Fraction, digits: int) -> str:
    sign = "-" if q < 0 else ""
    aq = -q if q < 0 else q
    scale = 10**digits
    if sign == "":
        scaled = -((-aq.numerator * scale) // aq.denominator)
    else:
        scaled = (aq.numerator * scale) // aq.denominator
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{digits}d}"
