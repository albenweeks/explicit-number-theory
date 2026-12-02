#!/usr/bin/env python3
"""
pass18_wheel_telescoping.py

Zero-float (`int` / `fractions.Fraction` ONLY) certification of Pass 18 Bucket B:
  1. Mod-210 Near-Zone Density Bound on [M, T_1] (T_1 = M + M / log M):
     Exhaustively certifies over Z/210Z that every 210-block contains exactly
     phi(210) = 48 coprime integers (density 48/210 = 8/35, hence <= 48 primes
     per 210-gap above 7) and maximum interval discrepancy
       max_{0<=a<210, 0<=r<=210} (#{k in (a, a+r] : gcd(k,210)=1} - (8/35)*r) = 14/5,
     attained on the half-open integer interval (10, 199] (a = 10, r = 189,
     containing 46 coprime integers, matching `WheelDiscrepancyV238.wheelCount_sharp_witness`).
     Replacing slope-1 on [M, T_1] cuts the near-zone tail error 4.17x (4.21x
     with exact endpoint kernel) at M = 4,095 and 4.36x at M = 100,003.
  2. Completely BT-Free Mod-30,030 Spoke Telescoping at M = 4,095:
     Decomposes n > 4,095 with gcd(n, 30,030) = 1 into phi(30,030) = 5,760
     arithmetic-progression spokes a_r + 30,030 * j, sums j in {0, 1} across
     all 5,760 coprime spokes (zero primality tests above 13), and bounds j >= 2
     via the elementary midpoint potential Phi_{30030}(u) = (log u + 1)/(30030*u)
     (kernel-verified per spoke in `SpokeMidpointV238` and `SpokeInfiniteTailV238`),
     certifying sum_{p > 4095} (log p)/(p(p-1)) < 0.00043696 -- beating
     U_{2.4225}(4,095) = 0.0005234057... by 16.51% with zero external
     sieve dependence.
  3. Internal BT-Free Mertens Constant B Enclosure:
     Combines the BT-free mod-30,030 spoke tail (< 0.00043696 / (2 log 4095)
     < 0.00002627) with internal prime-harmonic prefix blocks through 6,656
     (and 8,192) to prove 0.261483 < B < 0.261505 completely internally in
     `JacobsthalFormal` with zero external sieve dependence.
"""

from fractions import Fraction
from rational_iv_core import (
    SCALE24,
    FastDyadicLogTable,
    ceil_div,
    floor_div,
    format_decimal_ceil,
    format_decimal_floor,
    igcd,
    log_fraction_iv,
    sieve_primes_upto,
)


def certify_mod210_near_zone() -> dict:
    # 1-based indexing so pref[n] == #{k in (0, n] : gcd(k, 210) == 1},
    # matching Lean's `JacobsthalFormal.Pass18.wheelCount n` on (0, n].
    cop = [1 if igcd(k, 210) == 1 else 0 for k in range(1, 421)]
    phi_210 = sum(cop[:210])
    assert phi_210 == 48
    density = Fraction(phi_210, 210)
    assert density == Fraction(8, 35)

    pref = [0]
    for c in cop:
        pref.append(pref[-1] + c)
    for a in range(210):
        assert pref[a + 210] - pref[a] == 48

    # Exact maximum excess over all half-open intervals (a, a + r] with (a, r) in [0, 210) x [0, 210]:
    max_excess = Fraction(0, 1)
    witness = (0, 0)
    for a in range(210):
        for r in range(211):
            cnt = pref[a + r] - pref[a]
            exc = Fraction(cnt, 1) - density * r
            if exc > max_excess:
                max_excess = exc
                witness = (a, r)
    assert max_excess == Fraction(14, 5), f"Unexpected max excess {max_excess}"
    assert witness == (10, 189), f"Expected witness (10, 189), got {witness}"
    assert pref[10 + 189] - pref[10] == 46
    assert 35 * (pref[10 + 189] - pref[10]) == 8 * 189 + 98

    S = SCALE24
    results_by_M = {}
    for M in [4095, 100003]:
        logM_iv = log_fraction_iv(Fraction(M, 1), S)
        logM_lo = Fraction(logM_iv.lo, S)
        logM_hi = Fraction(logM_iv.hi, S)

        old_lo = Fraction(M, (M - 1) ** 2) / logM_hi
        old_hi = Fraction(M, (M - 1) ** 2) / logM_lo

        new_gM_hi = Fraction(8, 35) * old_hi + Fraction(28, 5 * (M - 1) ** 2)
        ratio_gM = old_lo / new_gM_hi

        T1_lo = Fraction(M, 1) + Fraction(M, 1) / logM_hi
        log_T1_lo = Fraction(log_fraction_iv(T1_lo, S).lo, S)
        T1_hi = Fraction(M, 1) + Fraction(M, 1) / logM_lo
        fM_hi = logM_hi / (M * (M - 1))
        fT1_lo = log_T1_lo / (T1_hi * (T1_hi - 1))
        new_exactK_hi = Fraction(8, 35) * old_hi + Fraction(14, 5) * (fM_hi - fT1_lo)
        ratio_exactK = old_lo / new_exactK_hi

        results_by_M[str(M)] = {
            "old_slope1_hi": format_decimal_ceil(old_hi, 12),
            "new_mod210_gM_hi": format_decimal_ceil(new_gM_hi, 12),
            "new_mod210_exactK_hi": format_decimal_ceil(new_exactK_hi, 12),
            "reduction_factor_gM": format_decimal_floor(ratio_gM, 4),
            "reduction_factor_exactK": format_decimal_floor(ratio_exactK, 4),
        }

    assert Fraction(results_by_M["4095"]["reduction_factor_gM"]) > Fraction(41, 10)
    return {
        "phi_210": phi_210,
        "density_exact": "8/35",
        "max_primes_per_210_gap_above_7": 48,
        "max_coprime_discrepancy_exact": f"{max_excess.numerator}/{max_excess.denominator}",
        "discrepancy_witness_half_open_a_r": list(witness),
        "discrepancy_witness_count": 46,
        "near_zone_comparisons": results_by_M,
    }


def certify_mod30030_spoke_telescoping_and_bt_free_B() -> dict:
    Q = 30030
    H = Q // 2  # 15015
    M = 4095
    spokes = [r for r in range(1, Q) if igcd(r, Q) == 1]
    assert len(spokes) == 5760

    log_tbl = FastDyadicLogTable()
    S = SCALE24

    m_min = 4096 + 2 * Q - 1
    assert m_min == 64155
    assert 4 * H < m_min
    log_m_min_lo, _ = log_tbl.log_nat_iv24(m_min)
    assert log_m_min_lo > 11 * S

    total_hi = 0
    total_lo_check = 0
    for r in spokes:
        ar = r if r > M else r + Q
        l0_lo, l0_hi = log_tbl.log_nat_iv24(ar)
        d0 = ar * (ar - 1)
        total_lo_check += floor_div(l0_lo, d0)
        total_hi += ceil_div(l0_hi, d0)

        y1 = ar + Q
        l1_lo, l1_hi = log_tbl.log_nat_iv24(y1)
        d1 = y1 * (y1 - 1)
        total_lo_check += floor_div(l1_lo, d1)
        total_hi += ceil_div(l1_hi, d1)

        ur = ar + 45044
        lu_lo, lu_hi = log_tbl.log_nat_iv24(ur)
        du = Q * ur
        total_lo_check += floor_div(lu_lo + S, du)
        total_hi += ceil_div(lu_hi + S, du)

    spoke_hi = Fraction(total_hi, S)
    assert spoke_hi < Fraction(43696, 10**8), f"Spoke bound {spoke_hi} >= 0.00043696"

    u24225_4095_lo = Fraction(523405747475682, 10**18)
    pct_gain = (u24225_4095_lo - spoke_hi) * 100 / u24225_4095_lo
    assert pct_gain > Fraction(1651, 100)

    gamma_p14_lo = Fraction(577215663659, 10**12)
    gamma_p14_hi = Fraction(577215664902, 10**12)
    pref4096_lo = Fraction(315705280819704641, 10**18)
    pref4096_hi = Fraction(315705839999719704, 10**18)
    log4095_lo = Fraction(log_fraction_iv(Fraction(4095, 1), S).lo, S)
    bt_free_b_tail_4095 = spoke_hi / (2 * log4095_lo)
    assert bt_free_b_tail_4095 < Fraction(2627, 10**8)

    B_bt_free_lo = gamma_p14_lo - pref4096_hi - bt_free_b_tail_4095
    assert B_bt_free_lo > Fraction(261483, 10**6)

    primes_8192 = [p for p in sieve_primes_upto(8191) if p >= 4096]
    lb_6656 = sum(Fraction(3 * p + 2, 6 * p**3) for p in primes_8192 if p < 6656)
    lb_8192 = sum(Fraction(3 * p + 2, 6 * p**3) for p in primes_8192)

    B_bt_free_hi_6656 = gamma_p14_hi - pref4096_lo - lb_6656
    B_bt_free_hi_8192 = gamma_p14_hi - pref4096_lo - lb_8192
    assert B_bt_free_hi_6656 < Fraction(261505, 10**6)
    assert B_bt_free_hi_8192 < Fraction(2615035, 10**7)

    primes_4095 = sieve_primes_upto(4095)
    mwp4095_lo = 0
    mwp4095_hi = 0
    for p in primes_4095:
        l_lo, l_hi = log_tbl.log_nat_iv24(p)
        d = p * (p - 1)
        mwp4095_lo += floor_div(l_lo, d)
        mwp4095_hi += ceil_div(l_hi, d)
    tail4095_lo = Fraction(946, 10**9)
    D_bt_free_4095_lo = -(gamma_p14_hi + Fraction(mwp4095_hi, S) + spoke_hi)
    D_bt_free_4095_hi = -(gamma_p14_lo + Fraction(mwp4095_lo, S) + tail4095_lo)

    return {
        "wheel_modulus": Q,
        "spokes_phi_30030": len(spokes),
        "wheel_density_exact": "192/1001",
        "explicit_periods_per_spoke": 2,
        "explicit_coprime_terms": 2 * len(spokes),
        "midpoint_min_u": m_min,
        "spoke_tail_4095_upper_decimal": format_decimal_ceil(spoke_hi, 12),
        "spoke_tail_4095_cap_rational": "43696/100000000",
        "u24225_4095_lower_decimal": "0.000523405747",
        "pct_improvement_over_u24225_4095": format_decimal_floor(pct_gain, 2),
        "bt_free_B_tail_4095_upper_decimal": format_decimal_ceil(bt_free_b_tail_4095, 12),
        "bt_free_B_lower_decimal": format_decimal_floor(B_bt_free_lo, 10),
        "bt_free_B_upper_at_6656_decimal": format_decimal_ceil(B_bt_free_hi_6656, 10),
        "bt_free_B_upper_at_8192_decimal": format_decimal_ceil(B_bt_free_hi_8192, 10),
        "bt_free_B_strictly_below_0261505": True,
        "bt_free_D_at_4095_decimal": [
            format_decimal_floor(D_bt_free_4095_lo, 9),
            format_decimal_ceil(D_bt_free_4095_hi, 9),
        ],
    }


def run_all() -> dict:
    return {
        "mod210_near_zone": certify_mod210_near_zone(),
        "mod30030_spoke_telescoping": certify_mod30030_spoke_telescoping_and_bt_free_B(),
    }


if __name__ == "__main__":
    res = run_all()
    nz = res["mod210_near_zone"]
    sp = res["mod30030_spoke_telescoping"]
    print("[PASS] pass18_wheel_telescoping.py verified:")
    print("  Witness (a, r) on (a, a+r]:", nz["discrepancy_witness_half_open_a_r"])
    print("  Mod-210 near-zone reduction (M=4095):", nz["near_zone_comparisons"]["4095"]["reduction_factor_gM"] + "x / " + nz["near_zone_comparisons"]["4095"]["reduction_factor_exactK"] + "x")
    print("  Mod-30,030 BT-free spoke tail (M=4095):", sp["spoke_tail_4095_upper_decimal"], f"({sp['pct_improvement_over_u24225_4095']}% below U_2.4225(4095))")
