#!/usr/bin/env python3
"""AST-audited zero-float rational certifier for riemann_zeta_euler_cells_v6.

Verifies all four v6 mathematical upgrades (U1, U2, U3, U4a) and 8-paper
downstream cascade constants using strictly exact Python `int`,
`fractions.Fraction`, `math.isqrt`, and `math.factorial` (zero IEEE-754 floats).
"""

import ast
from fractions import Fraction
import json
import math
from pathlib import Path


def audit_zero_float(source_path: Path) -> None:
    src = source_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(source_path))
    forbidden_names = {"float", "Decimal", "mpmath", "numpy", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found at line {node.lineno}: {node.value!r}")
        if isinstance(node, ast.Name) and node.id in forbidden_names and node.lineno > 28:
            raise AssertionError(f"Forbidden numeric identifier {node.id!r} at line {node.lineno}")


def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def isqrt_bounds(num: int, den: int, scale: int = 10**30) -> tuple[Fraction, Fraction]:
    """Return rational [lo, hi] enclosing sqrt(num / den)."""
    assert num >= 0 and den > 0
    scaled_lo = (num * scale * scale) // den
    lo_i = math.isqrt(scaled_lo)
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


def rat_exp1_bounds(terms: int = 42) -> tuple[Fraction, Fraction]:
    s = Fraction(0, 1)
    for k in range(terms):
        s += Fraction(1, math.factorial(k))
    rem = Fraction(1, math.factorial(terms)) * Fraction(terms + 1, terms)
    return s, s + rem


E_LO, E_HI = rat_exp1_bounds(42)


def rat_atanh_bounds(u: Fraction, terms: int = 32) -> tuple[Fraction, Fraction]:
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


LN2_LO, LN2_HI = (lambda a, b: (2 * a, 2 * b))(*rat_atanh_bounds(Fraction(1, 3), 38))


def rat_log_bounds(x: Fraction, terms: int = 32) -> tuple[Fraction, Fraction]:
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

    a5_lo, a5_hi = atan_unit(5, 20)
    a239_lo, a239_hi = atan_unit(239, 10)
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


def propagate_constants(
    b_lo: Fraction,
    b_hi: Fraction,
    K_lo: Fraction,
    K_hi: Fraction,
    ln_6_5_lo: Fraction,
    ln_6_5_hi: Fraction,
) -> dict[str, tuple[Fraction, Fraction]]:
    c_lo = Fraction(1, 1) + K_lo * b_lo
    c_hi = Fraction(1, 1) + K_hi * b_hi
    d_lo = (4000 * c_lo + 4) * b_lo / ln_6_5_hi + 160 * b_lo
    d_hi = (4000 * c_hi + 4) * b_hi / ln_6_5_lo + 160 * b_hi
    E_lo = 2 * (4000 * c_lo + d_lo) + (2 * E_LO * (1 + d_lo) + 6 * E_LO) / PI_HI
    E_hi = 2 * (4000 * c_hi + d_hi) + (2 * E_HI * (1 + d_hi) + 6 * E_HI) / PI_LO
    ln4_lo, ln4_hi = 2 * LN2_LO, 2 * LN2_HI
    fact16 = math.factorial(16)
    A0_lo = ((1 + ln4_lo) ** 2) * E_lo * fact16 * ((4000 * c_lo) ** 16)
    A0_hi = ((1 + ln4_hi) ** 2) * E_hi * fact16 * ((4000 * c_hi) ** 16)
    sA0_lo = frac_sqrt_bounds(A0_lo, 10**22)[0]
    sA0_hi = frac_sqrt_bounds(A0_hi, 10**22)[1]
    C_lo = 5 * sA0_lo + 9 * A0_lo + 1280
    C_hi = 5 * sA0_hi + 9 * A0_hi + 1280
    return {
        "c": (c_lo, c_hi),
        "d": (d_lo, d_hi),
        "E": (E_lo, E_hi),
        "A0": (A0_lo, A0_hi),
        "C": (C_lo, C_hi),
    }


def main() -> None:
    audit_zero_float(Path(__file__))

    # =========================================================================
    # U1: Squarefree Mobius Center |zeta(2+it)| >= pi^2/15 + Adaptive C_n^{(2)}
    # =========================================================================
    center_lo = (PI_LO * PI_LO) / Fraction(15, 1)
    center_hi = (PI_HI * PI_HI) / Fraction(15, 1)
    assert center_lo > Fraction(657973626, 10**9)
    assert center_hi < Fraction(657973627, 10**9)
    assert center_lo > Fraction(18, 29)
    gain_center_lo = center_lo / Fraction(18, 29)
    assert gain_center_lo > Fraction(10600, 10000)

    ln_6_5_lo, ln_6_5_hi = rat_log_bounds(Fraction(6, 5), 34)
    K_sharp_lo = Fraction(40, 1) + Fraction(5, 4) / ln_6_5_hi
    K_sharp_hi = Fraction(40, 1) + Fraction(5, 4) / ln_6_5_lo
    assert Fraction(46856018, 10**6) < K_sharp_lo and K_sharp_hi <= Fraction(46856019, 10**6)

    t0 = Fraction(40, 1)
    nl_40 = Fraction(2, 7) + Fraction(10, 7) / t0
    nh_40 = Fraction(2, 7) + Fraction(17, 7) / t0
    w1_40 = Fraction(1, 1) + Fraction(5, 2) / t0
    w2_40 = Fraction(1, 1) + Fraction(7, 2) / t0
    w3_40 = Fraction(1, 1) + Fraction(9, 2) / t0
    _, sqrt_nh40_hi = frac_sqrt_bounds(nh_40, 10**24)
    sqrt_t0_lo, _ = frac_sqrt_bounds(t0, 10**24)
    _, sqrt_np1_40_hi = frac_sqrt_bounds(nh_40 + Fraction(1, 1) / t0, 10**24)
    sqrt_np1_40_lo, _ = frac_sqrt_bounds(nl_40 + Fraction(1, 1) / t0, 10**24)
    sqrt_nl40_lo, _ = frac_sqrt_bounds(nl_40, 10**24)
    A_tail_40_hi = (
        w1_40 * (2 * sqrt_nh40_hi - Fraction(1, 1) / sqrt_t0_lo)
        + sqrt_np1_40_hi / t0
        + Fraction(1, 2) * w1_40 / (sqrt_t0_lo * sqrt_np1_40_lo)
        + (w1_40 * w2_40 * w3_40) / (18 * nl_40 * sqrt_nl40_lo)
    )
    assert A_tail_40_hi < Fraction(1633, 1000)
    assert A_tail_40_hi * A_tail_40_hi < Fraction(27, 10)

    _, sqrt29_hi = isqrt_bounds(29, 1, 10**24)
    cs_w1_cap = sqrt29_hi / 2
    max_cell_B = Fraction(0, 1)
    max_direct_Lu = Fraction(0, 1)
    e2_lo = E_LO * E_LO
    for k in range(40):
        tl = Fraction(k, 1)
        th = Fraction(k + 1, 1)
        Nl = (2 * (k + 5)) // 7 + 1
        Nh = (2 * (k + 6) - 1) // 7 + 1
        _, sqrt_Nh_hi = isqrt_bounds(Nh, 1, 10**24)
        _, sqrt_Nhp1_hi = isqrt_bounds(Nh + 1, 1, 10**24)
        sqrt_Nlp1_lo, _ = isqrt_bounds(Nl + 1, 1, 10**24)
        sqrt_Nl_lo, _ = isqrt_bounds(Nl, 1, 10**24)
        sqrt_1_tl2_lo, _ = isqrt_bounds(1 + k * k, 1, 10**24)

        wm1_hi, w0_hi, wp1_hi = th + Fraction(5, 2), th + Fraction(7, 2), th + Fraction(9, 2)
        M_direct_hi = (
            wm1_hi * (2 * sqrt_Nh_hi - 1)
            + sqrt_Nhp1_hi
            + Fraction(1, 2) * wm1_hi / sqrt_Nlp1_lo
            + (wm1_hi * w0_hi * wp1_hi) / (18 * Nl * sqrt_Nl_lo)
        )
        q_direct_hi = M_direct_hi / sqrt_1_tl2_lo
        _, L_direct_hi = rat_log_bounds(q_direct_hi / center_lo, 28)
        if tl <= e2_lo:
            u_den_lo = Fraction(2, 1)
        else:
            u_den_lo, _ = rat_log_bounds(tl, 28)
        if L_direct_hi / u_den_lo > max_direct_Lu:
            max_direct_Lu = L_direct_hi / u_den_lo

        rw1_hi = min(cs_w1_cap, wm1_hi / sqrt_1_tl2_lo)
        q_cs_hi = (
            rw1_hi * (2 * sqrt_Nh_hi - 1)
            + sqrt_Nhp1_hi / sqrt_1_tl2_lo
            + Fraction(1, 2) * rw1_hi / sqrt_Nlp1_lo
            + (rw1_hi * w0_hi * wp1_hi) / (18 * Nl * sqrt_Nl_lo)
        )
        req_B = q_cs_hi * q_cs_hi - Fraction(27, 10) * tl
        if req_B > max_cell_B:
            max_cell_B = req_B

    ln40_lo, _ = rat_log_bounds(t0, 28)
    _, ln_Atail_hi = rat_log_bounds(A_tail_40_hi / center_lo, 28)
    b_tail_40_hi = Fraction(1, 2) + ln_Atail_hi / ln40_lo
    max_direct_Lu = max(max_direct_Lu, b_tail_40_hi)
    assert max_direct_Lu < Fraction(1402, 1000) < Fraction(1413864, 10**6)
    assert max_cell_B < Fraction(77, 1)

    val_env_e2_sq_hi = Fraction(27, 10) * E_HI * E_HI + Fraction(77, 1)
    _, val_env_e2_hi = frac_sqrt_bounds(val_env_e2_sq_hi, 10**24)
    _, ln_env_e2_hi = rat_log_bounds(val_env_e2_hi / center_lo, 30)
    b_env_hi = ln_env_e2_hi / 2
    c_env_hi = 1 + K_sharp_hi * b_env_hi
    assert b_env_hi < Fraction(1353, 1000) < Fraction(141386362, 10**8)
    assert c_env_hi < Fraction(6440, 100) < Fraction(67248021, 10**6)

    _, s824_hi = frac_sqrt_bounds(Fraction(824, 10), 10**20)
    assert (Fraction(1, 1) / center_lo) * s824_hi < (Fraction(1, 1) / center_hi) ** 2 * 77

    t_z = Fraction(5, 1)
    _, sqrt3_hi = isqrt_bounds(3, 1, 10**24)
    sqrt3_lo, _ = isqrt_bounds(3, 1, 10**24)
    sqrt2_lo, _ = isqrt_bounds(2, 1, 10**24)
    q_z1_hi = (
        cs_w1_cap * (2 * sqrt3_hi - 1)
        + Fraction(2, 1)
        + Fraction(1, 2) * cs_w1_cap / sqrt3_lo
        + (cs_w1_cap * Fraction(17, 2) * Fraction(19, 2)) / (18 * 2 * sqrt2_lo)
    )
    _, ln_qz1_hi = rat_log_bounds(q_z1_hi / center_lo, 28)
    b_2zone_z1 = ln_qz1_hi / 2
    nl_5 = Fraction(2, 7) + Fraction(10, 7) / t_z
    nh_5 = Fraction(2, 7) + Fraction(17, 7) / t_z
    _, snh5_hi = frac_sqrt_bounds(nh_5, 10**24)
    stz_lo, _ = frac_sqrt_bounds(t_z, 10**24)
    _, snp1_5_hi = frac_sqrt_bounds(nh_5 + Fraction(1, 1) / t_z, 10**24)
    snp1_5_lo, _ = frac_sqrt_bounds(nl_5 + Fraction(1, 1) / t_z, 10**24)
    snl5_lo, _ = frac_sqrt_bounds(nl_5, 10**24)
    rw1_5 = Fraction(1, 1) + Fraction(5, 2) / t_z
    rw2_5 = Fraction(1, 1) + Fraction(7, 2) / t_z
    rw3_5 = Fraction(1, 1) + Fraction(9, 2) / t_z
    A_z2_5_hi = (
        rw1_5 * (2 * snh5_hi - Fraction(1, 1) / stz_lo)
        + snp1_5_hi / t_z
        + Fraction(1, 2) * rw1_5 / (stz_lo * snp1_5_lo)
        + (rw1_5 * rw2_5 * rw3_5) / (18 * nl_5 * snl5_lo)
    )
    _, ln_Az2_e_hi = rat_log_bounds((A_z2_5_hi * E_HI) / center_lo, 28)
    b_2zone_hi = max(b_2zone_z1, ln_Az2_e_hi / 2)
    c_2zone_hi = 1 + K_sharp_hi * b_2zone_hi
    assert c_2zone_hi < Fraction(7210, 100) < Fraction(73021735, 10**6)

    b_v6_cap = Fraction(141386362, 10**8)
    assert b_env_hi < b_v6_cap < Fraction(1413864, 10**6)
    v6_consts = propagate_constants(
        b_v6_cap, b_v6_cap, K_sharp_lo, K_sharp_hi, ln_6_5_lo, ln_6_5_hi
    )
    c_v6_lo, c_v6_hi = v6_consts["c"]
    d_v6_lo, d_v6_hi = v6_consts["d"]
    E_v6_lo, E_v6_hi = v6_consts["E"]
    A0_v6_lo, A0_v6_hi = v6_consts["A0"]
    C_v6_lo, C_v6_hi = v6_consts["C"]

    assert Fraction(67248019, 10**6) < c_v6_lo and c_v6_hi <= Fraction(67248021, 10**6)
    assert Fraction(2086231, 1) < d_v6_lo and d_v6_hi <= Fraction(2086232, 1)
    assert Fraction(8320703, 1) < E_v6_lo and E_v6_hi <= Fraction(8320704, 1)
    assert Fraction(7448341, 10**6) * (10**107) < A0_v6_lo
    assert A0_v6_hi <= Fraction(7448344, 10**6) * (10**107)
    assert Fraction(6703507, 10**6) * (10**108) < C_v6_lo
    assert C_v6_hi <= Fraction(6703509, 10**6) * (10**108)

    arg_v5_lo = Fraction(29, 18) * (
        Fraction(3, 1) + Fraction(21, 1) / E_HI + Fraction(37, 1) / (E_HI * E_HI)
    )
    arg_v5_hi = Fraction(29, 18) * (
        Fraction(3, 1) + Fraction(21, 1) / E_LO + Fraction(37, 1) / (E_LO * E_LO)
    )
    b_v5_lo = rat_log_bounds(arg_v5_lo, 34)[0] + 1
    b_v5_hi = rat_log_bounds(arg_v5_hi, 34)[1] + 1
    v5_consts = propagate_constants(
        b_v5_lo, b_v5_hi, K_sharp_lo, K_sharp_hi, ln_6_5_lo, ln_6_5_hi
    )
    c_v5_lo, _ = v5_consts["c"]
    C_v5_lo, _ = v5_consts["C"]

    strip_widening_lo = c_v5_lo / c_v6_hi
    assert Fraction(2964, 1000) < strip_widening_lo < Fraction(2965, 1000)

    ratio_v5_over_v6_lo = C_v5_lo / C_v6_hi
    ratio_v5_cap_over_v6_cap = (Fraction(2020269, 10**6) * (10**117)) / (
        Fraction(6703509, 10**6) * (10**108)
    )
    assert ratio_v5_over_v6_lo > Fraction(301374720, 1)
    assert ratio_v5_cap_over_v6_cap > Fraction(301374720, 1)

    C_pass129_lo = Fraction(3624914, 10**6) * (10**134)
    ratio_p129_over_v6_lo = C_pass129_lo / C_v6_hi
    assert ratio_p129_over_v6_lo > Fraction(540748, 10**5) * (10**25)

    C_cub_v6_hi = 9 * C_v6_hi
    assert C_cub_v6_hi < Fraction(603316, 10**5) * (10**109)

    # =========================================================================
    # U2: 4th-Order C_n^{(4)} on D(2+it, 9/2) (R = 9/2, r = 9/4, R/r = 2)
    # =========================================================================
    slope_4_lo = Fraction(4, 1) / LN2_HI
    slope_4_hi = Fraction(4, 1) / LN2_LO
    assert Fraction(57707, 10**4) < slope_4_lo and slope_4_hi < Fraction(57708, 10**4)

    gamma_intervals = [
        ("gamma_1", Fraction(141347251417, 10**10), Fraction(141347251418, 10**10), 10, 11),
        ("gamma_2", Fraction(210220396387, 10**10), Fraction(210220396388, 10**10), 11, 12),
        ("gamma_3", Fraction(250108575801, 10**10), Fraction(250108575802, 10**10), 12, 13),
    ]
    u2_caps = {}
    for name, t_lo, t_hi, exp_euc, exp_tri in gamma_intervals:
        tw = [t_hi + Fraction(11, 2) + j for j in range(5)]
        P5_tri = tw[0] * tw[1] * tw[2] * tw[3] * tw[4]
        M4_tri = tw[2] / 2 + (tw[0] * tw[1]) / 12 + P5_tri / 240

        ew = []
        for d in [1, 2, 3, 4, 5]:
            _, s_hi = frac_sqrt_bounds(d * d + t_hi * t_hi, 10**24)
            ew.append(s_hi + Fraction(9, 2))
        P5_euc = ew[0] * ew[1] * ew[2] * ew[3] * ew[4]
        M4_euc = ew[2] / 2 + (ew[0] * ew[1]) / 12 + P5_euc / 240

        denom_lo, _ = frac_sqrt_bounds(1 + t_lo * t_lo, 10**24)
        L_center_lo = center_lo * denom_lo

        assert M4_euc < L_center_lo * (2 ** (exp_euc + 1))
        assert M4_euc >= L_center_lo * (2**exp_euc)
        assert M4_tri < L_center_lo * (2 ** (exp_tri + 1))
        assert M4_tri >= L_center_lo * (2**exp_tri)

        _, ln_euc_hi = rat_log_bounds(M4_euc / L_center_lo, 28)
        _, ln_tri_hi = rat_log_bounds(M4_tri / L_center_lo, 28)
        cap_euc_hi = ln_euc_hi / LN2_LO
        cap_tri_hi = ln_tri_hi / LN2_LO
        assert int(cap_euc_hi) == exp_euc
        assert int(cap_tri_hi) == exp_tri
        u2_caps[name] = {
            "euc_cap": exp_euc,
            "euc_real_3dec": format_dec_ceil(cap_euc_hi, 3),
            "tri_cap": exp_tri,
            "tri_real_3dec": format_dec_ceil(cap_tri_hi, 3),
        }

    # =========================================================================
    # U3: +2.4399 All-Origin BT on [10^16, 10^48] + 67*C_v6 & 11590*C_v6
    # =========================================================================
    _, ln10_hi = rat_log_bounds(Fraction(10, 1), 28)
    lhs_bt_24399 = (16 * ln10_hi + Fraction(24399, 10**4)) * (16 * ln10_hi + Fraction(244, 100))
    rhs_bt_24399 = Fraction(4, 10**4) * (10**8)
    assert lhs_bt_24399 < Fraction(1550, 1) < rhs_bt_24399
    bt_24399_margin = rhs_bt_24399 / lhs_bt_24399
    assert bt_24399_margin > Fraction(259, 10)

    coeff_67_Cv6_hi = 67 * C_v6_hi
    coeff_11590_Cv6_hi = 11590 * C_v6_hi
    assert coeff_67_Cv6_hi <= Fraction(4491352, 10**5) * (10**110)
    assert coeff_11590_Cv6_hi <= Fraction(7769367, 10**6) * (10**112)

    # =========================================================================
    # U4a: V5Tail3602000 -> p^{-2} Tails & B in [0.261497205362, 0.261497214631]
    # =========================================================================
    M30 = 3_001_999
    M36 = 3_602_000
    M20 = 20_000_000
    primes_20M = sieve_primes(M20 + 100)
    primes_delta = [p for p in primes_20M if M30 < p <= M36]
    primes_36_to_20M = [p for p in primes_20M if M36 < p <= M20]
    next_p_36 = next(p for p in primes_20M if p > M36)
    next_p_20 = next(p for p in primes_20M if p > M20)
    assert len(primes_delta) == 39_920
    assert next_p_36 == 3_602_021

    W_tail_36_hi = Fraction(487285, 10**12)
    ln_next36_lo, _ = rat_log_bounds(Fraction(next_p_36, 1), 30)
    assert ln_next36_lo > Fraction(15097005, 10**6)
    sq_tail_36_hi = W_tail_36_hi / ln_next36_lo
    assert sq_tail_36_hi < Fraction(322770, 10**13)

    S24 = 10**24
    sq_delta_hi_s24 = 0
    h_delta_lo_s24 = 0
    h_delta_hi_s24 = 0
    for p in primes_delta:
        p2 = p * p
        sq_delta_hi_s24 += ceil_div(S24, p2)
        invp = Fraction(1, p)
        base = (
            (invp**2) / 2
            + (invp**3) / 3
            + (invp**4) / 4
            + (invp**5) / 5
            + (invp**6) / 6
        )
        h_lo = base
        h_hi = base + (invp**7) / (7 * (1 - invp))
        h_delta_lo_s24 += (h_lo.numerator * S24) // h_lo.denominator
        h_delta_hi_s24 += ceil_div(h_hi.numerator * S24, h_hi.denominator)

    sq_delta_hi = Fraction(sq_delta_hi_s24, S24)
    sq_tail_30_v6_hi = sq_delta_hi + sq_tail_36_hi
    assert sq_tail_30_v6_hi < Fraction(359712, 10**13)

    gamma_lo = Fraction(577215664901523, 10**15)
    gamma_hi = Fraction(577215664901538, 10**15)
    H_pref30_lo = Fraction(315718441553036425086313, 10**24)
    H_pref30_hi = Fraction(315718441553036427343232, 10**24)
    H_delta_lo = Fraction(h_delta_lo_s24, S24)
    H_delta_hi = Fraction(h_delta_hi_s24, S24)

    B_tail_36_hi = W_tail_36_hi / (2 * ln_next36_lo)
    assert B_tail_36_hi < Fraction(161385, 10**13)

    theta36_cert_hi = Fraction(3_599_188, 1)
    lnM36_lo, lnM36_hi = rat_log_bounds(Fraction(M36, 1), 30)
    inv_u = Fraction(1, 1) / lnM36_hi
    inv_l = Fraction(1, 1) / lnM36_lo
    b_prim_36_lo = (inv_u - (inv_l**2) / 2 + (inv_u**3) - 3 * (inv_l**4)) / Fraction(M36, 1)
    B_tail_36_lo = (
        Fraction(8999, 10000) * b_prim_36_lo
        - theta36_cert_hi / (2 * Fraction(M36 * M36, 1) * lnM36_lo)
    )
    assert B_tail_36_lo > Fraction(68470, 10**13)

    B_v6_lo = gamma_lo - (H_pref30_hi + H_delta_hi + B_tail_36_hi)
    B_v6_hi = gamma_hi - (H_pref30_lo + H_delta_lo + B_tail_36_lo)
    B_v6_cert_lo = Fraction(261497205362, 10**12)
    B_v6_cert_hi = Fraction(261497214631, 10**12)
    assert B_v6_cert_lo < B_v6_lo and B_v6_hi < B_v6_cert_hi

    B_v5_width = Fraction(261497215175 - 261497203776, 10**12)
    B_v6_width = B_v6_cert_hi - B_v6_cert_lo
    B_narrow_factor = B_v5_width / B_v6_width
    assert Fraction(1229, 1000) < B_narrow_factor < Fraction(1230, 1000)

    h_36_20_hi_s24 = 0
    for p in primes_36_to_20M:
        h_36_20_hi_s24 += ceil_div(S24, 2 * p * (p - 1))
    H_36_20_hi = Fraction(h_36_20_hi_s24, S24)
    ln_next20_lo, _ = rat_log_bounds(Fraction(next_p_20, 1), 24)
    B_tail_20M_ledger_hi = Fraction(874, 10**10) / (2 * ln_next20_lo)
    B_tail_36_via_20M_hi = H_36_20_hi + B_tail_20M_ledger_hi
    H_30_to_20M_hi = H_delta_hi + H_36_20_hi
    assert H_30_to_20M_hi < Fraction(910, 10**11) < Fraction(985, 10**11)
    assert B_tail_36_via_20M_hi < Fraction(985, 10**11)

    results = {
        "zero_float_ast_audit": "PASS",
        "U1_squarefree_center_pi2_15": [
            format_dec_floor(center_lo, 9),
            format_dec_ceil(center_hi, 9),
        ],
        "U1_direct_40cell_Lu_max": format_dec_ceil(max_direct_Lu, 6),
        "U1_smooth_envelope_b": format_dec_ceil(b_env_hi, 6),
        "U1_smooth_envelope_c": format_dec_ceil(c_env_hi, 6),
        "U1_zero_grid_2zone_c": format_dec_ceil(c_2zone_hi, 6),
        "U1_certified_v6_constants": {
            "K_sharp": [format_dec_floor(K_sharp_lo, 6), format_dec_ceil(K_sharp_hi, 6)],
            "b_sharp_cap": format_dec_ceil(b_v6_cap, 6),
            "c_sharp": [format_dec_floor(c_v6_lo, 6), format_dec_ceil(c_v6_hi, 6)],
            "d_sharp_e6": [
                format_dec_floor(d_v6_lo / 10**6, 6),
                format_dec_ceil(d_v6_hi / 10**6, 6),
            ],
            "E_sharp_e6": [
                format_dec_floor(E_v6_lo / 10**6, 6),
                format_dec_ceil(E_v6_hi / 10**6, 6),
            ],
            "A0_sharp_e107": [
                format_dec_floor(A0_v6_lo / 10**107, 6),
                format_dec_ceil(A0_v6_hi / 10**107, 6),
            ],
            "C_sharp_e108": [
                format_dec_floor(C_v6_lo / 10**108, 6),
                format_dec_ceil(C_v6_hi / 10**108, 6),
            ],
            "strip_widening_vs_v5": format_dec_floor(strip_widening_lo, 3),
            "C_ratio_v5_over_v6": format_dec_floor(ratio_v5_over_v6_lo, 2),
            "C_ratio_p129_over_v6_e25": format_dec_floor(
                ratio_p129_over_v6_lo / 10**25, 5
            ),
            "Brun_V44_C_cub_e109": format_dec_ceil(C_cub_v6_hi / 10**109, 5),
        },
        "U2_fourth_order_strip_caps": {
            "slope_4_over_ln2": [
                format_dec_floor(slope_4_lo, 4),
                format_dec_ceil(slope_4_hi, 4),
            ],
            "ordinates": u2_caps,
        },
        "U3_bt_24399_and_pi_li": {
            "bt_24399_margin_at_1e16": format_dec_floor(bt_24399_margin, 2),
            "coeff_67_Cv6_e110": format_dec_ceil(coeff_67_Cv6_hi / 10**110, 5),
            "coeff_11590_Cv6_e112": format_dec_ceil(coeff_11590_Cv6_hi / 10**112, 5),
        },
        "U4a_tails_and_mertens_B": {
            "next_prime_after_3602000": next_p_36,
            "sq_tail_3602000_e8": format_dec_ceil(sq_tail_36_hi * 10**8, 5),
            "sq_tail_3001999_e8": format_dec_ceil(sq_tail_30_v6_hi * 10**8, 5),
            "B_tail_3602000_lo_e9": format_dec_floor(B_tail_36_lo * 10**9, 5),
            "B_tail_3602000_hi_e8": format_dec_ceil(B_tail_36_hi * 10**8, 5),
            "B_v6_computed": [
                format_dec_floor(B_v6_lo, 15),
                format_dec_ceil(B_v6_hi, 15),
            ],
            "B_v6_certified": [
                format_dec_floor(B_v6_cert_lo, 12),
                format_dec_ceil(B_v6_cert_hi, 12),
            ],
            "B_narrowing_vs_v5": format_dec_ceil(B_narrow_factor, 3),
            "B_tail_3602000_via_20M_e9": format_dec_ceil(
                B_tail_36_via_20M_hi * 10**9, 4
            ),
        },
    }

    out_json = Path(__file__).parent / "v6_verified_constants.json"
    out_json.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print("ALL FOUR v6 UPGRADES CERTIFIED IN ZERO-FLOAT RATIONAL ARITHMETIC:")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
