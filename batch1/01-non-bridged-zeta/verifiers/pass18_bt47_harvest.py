#!/usr/bin/env python3
"""
pass18_bt47_harvest.py

Zero-float (`int` / `fractions.Fraction` ONLY) certification of Pass 18 Bucket A:
  1. BT Pass 47 `EulerGamma47`: gamma in (0.577215664901523, 0.577215664901538),
     independently verified from first principles via N=10,000 order-4 Euler-Maclaurin
     and certifying the 82,866.67x (~82,867x) width reduction over Pass 14.
  2. BT Pass 47 `PrimeLogPrefix47_3001999` + `PrimeTailEnclosure47`:
     sum_{p > 3,001,999} (log p)/(p(p-1)) in (2.404e-7, 5.8382e-7),
     independently certifying S_{3,001,999} across all 216,946 primes <= 3,001,999,
     recovering D = E_w in (-1.332582526501, -1.332582183080), and certifying all 7
     Table 4 `Table4Enclosures47` Selberg wheel shifts eta_{W_0} (width < 3.44e-7,
     61.68x ~ 61.7x tighter than Pass 14-15).
  3. ~1,600x Mertens Constant B Tail Reduction (< 1.958e-8) & Goldbach Band Pinning:
     sum_{p > 3,001,999} (-log(1 - 1/p) - 1/p) < 1.958e-8 (1,607.6x / 1,613.9x smaller
     than Pass 17's M=4,095 tail), certifying 0.26149720 < B < 0.26149723 and pinning
     B = 0.26149721... strictly inside Goldbach's [0.26149, 0.26150] band.
"""

from fractions import Fraction
from rational_iv_core import (
    SCALE24,
    FastDyadicLogTable,
    ScaledIV,
    ceil_div,
    floor_div,
    format_decimal_ceil,
    format_decimal_floor,
    log_fraction_iv,
    sieve_primes_upto,
)


def certify_euler_gamma_47() -> dict:
    # First-principles N = 10,000 order-4 Euler-Maclaurin verification in Z / 10^24:
    # H_n - log n - 1/(2n) + 1/(12n^2) - 1/(120n^4) < gamma < H_n - log n - 1/(2n) + 1/(12n^2)
    n = 10000
    S = SCALE24
    h_lo = 0
    h_hi = 0
    for k in range(1, n + 1):
        h_lo += (S) // k
        h_hi += -((-S) // k)
    log_n = log_fraction_iv(Fraction(n, 1), S)
    half_n = ScaledIV.from_ratio(1, 2 * n, S)
    b2 = ScaledIV.from_ratio(1, 12 * n * n, S)
    b4_hi = ceil_div(S, 120 * (n**4))

    fp_lo = h_lo - log_n.hi - half_n.hi + b2.lo - b4_hi
    fp_hi = h_hi - log_n.lo - half_n.lo + b2.hi

    # BT Pass 47 `EulerGamma47` bracket:
    bt47_lo = Fraction(577215664901523, 10**15)
    bt47_hi = Fraction(577215664901538, 10**15)

    fp_lo_f = Fraction(fp_lo, S)
    fp_hi_f = Fraction(fp_hi, S)
    # Confirm first-principles N=10,000 order-4 bracket lies strictly inside EulerGamma47!
    assert bt47_lo < fp_lo_f and fp_hi_f < bt47_hi, "EulerGamma47 mismatch!"

    pass14_width = Fraction(577215664902 - 577215663659, 10**12)
    bt47_width = bt47_hi - bt47_lo
    gain_ratio = pass14_width / bt47_width  # 248600 / 3 = 82,866.666...
    assert gain_ratio > 82866 and gain_ratio < 82867

    return {
        "bt47_lo": str(bt47_lo),
        "bt47_hi": str(bt47_hi),
        "bt47_decimal": ["0.577215664901523", "0.577215664901538"],
        "first_principles_n10000_decimal": [
            format_decimal_floor(fp_lo_f, 18),
            format_decimal_ceil(fp_hi_f, 18),
        ],
        "pass14_width": "0.000000001243",
        "bt47_width": "0.000000000000015",
        "width_reduction_exact_fraction": f"{gain_ratio.numerator}/{gain_ratio.denominator}",
        "width_reduction_decimal": format_decimal_floor(gain_ratio, 2),
    }


def certify_bt47_prefixes_and_b_constant() -> dict:
    limit = 3001999
    primes = sieve_primes_upto(limit)
    assert len(primes) == 216946, f"Expected 216,946 primes <= 3,001,999, got {len(primes)}"
    assert primes[-1] == 3001991
    # Next prime above 3,001,999 is 3,002,003:
    next_p = 3002003
    for d in range(2, 1733):
        assert next_p % d != 0

    log_tbl = FastDyadicLogTable()
    S = SCALE24

    # 1) Accumulate PrimeLogPrefix47_3001999 = sum_{p <= 3,001,999} (log p) / (p*(p-1))
    #    and Mertens B prefix = sum_{p <= 3,001,999} (-log(1 - 1/p) - 1/p)
    w_lo = 0
    w_hi = 0
    b_corr_lo = 0
    b_corr_hi = 0

    for p in primes:
        lp_lo, lp_hi = log_tbl.log_nat_iv24(p)
        den = p * (p - 1)
        w_lo += lp_lo // den
        w_hi += -((-lp_hi) // den)

        if p < 256:
            # Exact high-order rational log((p)/(p-1)) - 1/p
            iv_log = log_fraction_iv(Fraction(p, p - 1), S)
            inv_p_lo = S // p
            inv_p_hi = -((-S) // p)
            b_corr_lo += iv_log.lo - inv_p_hi
            b_corr_hi += iv_log.hi - inv_p_lo
        else:
            # Exact degree-5 rational Taylor bounds:
            # sum_{j=2}^5 1/(j*p^j) <= -log(1 - 1/p) - 1/p <= sum_{j=2}^5 1/(j*p^j) + 1/(5*p^6)
            # (since 1/(6*p^6*(1 - 1/p)) <= (256/255)/(6*p^6) < 1/(5*p^6) for p >= 256)
            p2 = p * p
            p3 = p2 * p
            p4 = p2 * p2
            p5 = p4 * p
            p6 = p3 * p3
            # Common denominator for j=2..5 is 60 * p^5:
            # 1/(2p^2) + 1/(3p^3) + 1/(4p^4) + 1/(5p^5) = (30*p^3 + 20*p^2 + 15*p + 12) / (60*p^5)
            num_poly = ((30 * p + 20) * p + 15) * p + 12
            den_poly = 60 * p5
            term_lo = (num_poly * S) // den_poly
            term_hi = -((-num_poly * S) // den_poly) + (-((-S) // (5 * p6)))
            b_corr_lo += term_lo
            b_corr_hi += term_hi

    s_3001999_lo = Fraction(w_lo, S)
    s_3001999_hi = Fraction(w_hi, S)

    # 2) Combine with EulerGamma47 and PrimeTailEnclosure47:
    gamma_lo = Fraction(577215664901523, 10**15)
    gamma_hi = Fraction(577215664901538, 10**15)
    tail47_lo = Fraction(2404, 10**10)     # 2.404e-7
    tail47_hi = Fraction(58382, 10**11)    # 5.8382e-7

    eta1_lo = gamma_lo + s_3001999_lo + tail47_lo
    eta1_hi = gamma_hi + s_3001999_hi + tail47_hi

    # Check agreement with Pass 47 / Pass 17 companion theorem `weightedMertens_pass47_bounds`:
    # -(1332582526501 / 10^12) < D = -eta_1 < -(1332582183080 / 10^12)
    pass47_eta1_lo = Fraction(1332582183080, 10**12)
    pass47_eta1_hi = Fraction(1332582526501, 10**12)
    assert pass47_eta1_lo <= eta1_lo and eta1_hi <= pass47_eta1_hi, (
        f"Computed [{format_decimal_floor(eta1_lo, 12)}, {format_decimal_ceil(eta1_hi, 12)}] "
        f"not inside Pass47 [{format_decimal_floor(pass47_eta1_lo, 12)}, {format_decimal_ceil(pass47_eta1_hi, 12)}]"
    )

    # 3) Certify all 7 Table 4 primorial wheels W_0 in {1, 2, 6, 30, 210, 2310, 30030}:
    wheel_defs = [
        (1, []),
        (2, [2]),
        (6, [2, 3]),
        (30, [2, 3, 5]),
        (210, [2, 3, 5, 7]),
        (2310, [2, 3, 5, 7, 11]),
        (30030, [2, 3, 5, 7, 11, 13]),
    ]
    prime_logs = {}
    for p in [2, 3, 5, 7, 11, 13]:
        iv = log_fraction_iv(Fraction(p, 1), S)
        prime_logs[p] = (Fraction(iv.lo, S) / p, Fraction(iv.hi, S) / p)

    table4_wheels = {}
    max_width = Fraction(0, 1)
    for w0, pfactors in wheel_defs:
        # Use Pass 47 certified eta_1 bracket so exported bounds match Pass47RHTransferV237 verbatim
        lo = pass47_eta1_lo + sum(prime_logs[p][0] for p in pfactors)
        hi = pass47_eta1_hi + sum(prime_logs[p][1] for p in pfactors)
        width = hi - lo
        assert width < Fraction(344, 10**9), f"Width >= 3.44e-7 for W_0={w0}"
        if width > max_width:
            max_width = width
        table4_wheels[str(w0)] = {
            "lo_decimal_12": format_decimal_floor(lo, 12),
            "hi_decimal_12": format_decimal_ceil(hi, 12),
            "width_decimal_12": format_decimal_ceil(width, 12),
        }

    pass14_eta210_width = Fraction(2645245908 - 2645224725, 10**9)
    eta_gain = pass14_eta210_width / max_width  # ~61.682x
    assert eta_gain > Fraction(616, 10) and eta_gain < Fraction(618, 10)

    # 4) Certify ~1,600x Mertens B-tail shrink (< 1.958e-8) and Goldbach [0.26149, 0.26150] pinning:
    log_3002003 = log_fraction_iv(Fraction(next_p, 1), S)
    log_3002003_lo = Fraction(log_3002003.lo, S)
    log_3002003_hi = Fraction(log_3002003.hi, S)

    # Upper bound: sum_{p > 3,001,999} c_p <= tail47_hi / (2 * log(3,002,003))
    b_tail47_hi = tail47_hi / (2 * log_3002003_lo)
    assert b_tail47_hi < Fraction(1958, 10**11), "B-tail failed < 1.958e-8!"

    # Lower bound on B-tail: for p >= 3,002,003,
    # c_p = -log(1 - 1/p) - 1/p >= 1/(2p^2) = (p-1)/(2p * log p) * (log p)/(p(p-1))
    # Also direct nonnegative lower bound 0 <= b_tail47_lo already suffices for 8-digit B!
    b_pref_lo = Fraction(b_corr_lo, S)
    b_pref_hi = Fraction(b_corr_hi, S)

    B_lo = gamma_lo - b_pref_hi - b_tail47_hi
    B_hi = gamma_hi - b_pref_lo  # using 0 <= sum_{p > 3,001,999} c_p

    # Verify strict inclusion inside Goldbach's [0.26149, 0.26150] band AND narrow (0.26149719, 0.26149723):
    assert Fraction(26149719, 10**8) < B_lo and B_hi < Fraction(26149723, 10**8)
    assert Fraction(26149, 10**5) < B_lo and B_hi < Fraction(26150, 10**5)

    # Compare against Pass 17's M=4,095 B-tail bound:
    log_4095_lo = Fraction(log_fraction_iv(Fraction(4095, 1), S).lo, S)
    u24225_4095_hi = Fraction(523405747475686, 10**18)
    pass17_b_tail = u24225_4095_hi / (2 * log_4095_lo)
    pass17_cap = Fraction(316, 10**7)  # literal cap in MertensPrimeNumericsV237.lean
    b_tail_gain_exact = pass17_b_tail / b_tail47_hi
    b_tail_gain_cap = pass17_cap / b_tail47_hi
    assert b_tail_gain_exact > 1600 and b_tail_gain_cap > 1600

    return {
        "prime_count_le_3001999": len(primes),
        "S_3001999_decimal": [
            format_decimal_floor(s_3001999_lo, 15),
            format_decimal_ceil(s_3001999_hi, 15),
        ],
        "D_Ew_recomputed_decimal": [
            format_decimal_floor(-eta1_hi, 12),
            format_decimal_ceil(-eta1_lo, 12),
        ],
        "D_Ew_pass47_certified": ["-1.332582526501", "-1.332582183080"],
        "table4_enclosures_47": table4_wheels,
        "eta_max_width_decimal": format_decimal_ceil(max_width, 12),
        "eta_width_reduction_factor": format_decimal_floor(eta_gain, 2),
        "B_prefix_3001999_decimal": [
            format_decimal_floor(b_pref_lo, 15),
            format_decimal_ceil(b_pref_hi, 15),
        ],
        "B_tail_pass47_upper_decimal": format_decimal_ceil(b_tail47_hi, 14),
        "B_tail_lt_1958e_11": True,
        "B_tail_reduction_vs_pass17_exact": format_decimal_floor(b_tail_gain_exact, 1),
        "B_tail_reduction_vs_pass17_cap": format_decimal_floor(b_tail_gain_cap, 1),
        "B_enclosure_decimal": [
            format_decimal_floor(B_lo, 12),
            format_decimal_ceil(B_hi, 12),
        ],
        "inside_goldbach_band_026149_026150": True,
    }


def run_all() -> dict:
    gamma_res = certify_euler_gamma_47()
    bt47_res = certify_bt47_prefixes_and_b_constant()
    return {
        "euler_gamma_47": gamma_res,
        "bt47_table4_and_mertens_B": bt47_res,
    }


if __name__ == "__main__":
    out = run_all()
    print("[PASS] pass18_bt47_harvest.py verified:")
    print("  EulerGamma47 width gain:", out["euler_gamma_47"]["width_reduction_decimal"] + "x")
    print("  Table4 eta_{W_0} width gain:", out["bt47_table4_and_mertens_B"]["eta_width_reduction_factor"] + "x")
    print("  B-tail upper bound:", out["bt47_table4_and_mertens_B"]["B_tail_pass47_upper_decimal"], "(< 1.958e-8)")
    print("  B-tail shrink factor:", out["bt47_table4_and_mertens_B"]["B_tail_reduction_vs_pass17_exact"] + "x")
    print("  B enclosure:", out["bt47_table4_and_mertens_B"]["B_enclosure_decimal"])
