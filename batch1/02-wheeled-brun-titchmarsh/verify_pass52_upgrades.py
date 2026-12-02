#!/usr/bin/env python3
"""AST-audited zero-float verification of Pass 50-52 upgrades:
1. Unique optimality of W_0 = 30,030 across all 256 squarefree wheels W_0 | Q_8 = 9,699,690
   via exact cancellation of 2*eta_1 - log(450/pi^4) - 1 and 2^omega(W_0) inclusion-exclusion
   midpoint-palindrome witnesses (completely independent of the eta_1 / pi^2 ledgers), plus
   the absolute enclosure C_asymp(30,030) in (2.435468392068, 2.435468449289).
2. Covering duality consequence j(30,030) = 22 (L_30030(21) = 0, L_30030(22) = 1) and exact
   36-integer sub-PNT classification {2 <= k <= 48 : U_30030(k) < k / log k}.
3. Complete 1 < y <= 50 verification of Theorem 1.2(1):
   - 2 - log 3 > 9/10 = 0.9 (the tight k = 4 cluster {2, 3, 5}),
   - inf_{y in (k-1, k]} (2y/B*(k) - log y) > 9/10 for every integer 2 <= k <= 50 with k != 6
     (with B*(2) = 2 giving y - log y > 1 > 9/10 as y -> 1+),
   - non-{2,3,5,7} branch at k = 6 exceeds 9/10,
   - x = 0 shift S(0, y) > 3/2 > 9/10 across (1, 60], and
   - quantitative stability 0 < 2 - x <= y - 5 <= (10/3)*(S(x,y) - xi_1*) (forcing x > 1.9685)
     whenever S(x, y) < 9/10.
"""

import ast
from fractions import Fraction
import itertools
import pathlib
import time

WITNESS_N_STAR = {
    30: 19, 42: 31, 66: 49, 78: 61, 102: 79, 114: 91, 70: 43, 110: 73,
    210: 199, 330: 113, 390: 139, 510: 109, 570: 199, 462: 115, 546: 115, 714: 283,
    798: 199, 858: 841, 1122: 379, 1254: 313, 1326: 283, 1482: 319, 1938: 421, 770: 183,
    910: 113, 1190: 183, 1330: 533, 1430: 503, 1870: 623, 2090: 733, 2210: 791, 2470: 891,
    3230: 1303, 2002: 733, 2618: 621, 2926: 733, 3094: 1205, 3458: 1571, 4522: 423, 4862: 4739,
    5434: 2449, 1155: 634, 1365: 1307, 1785: 257, 1995: 1097, 2145: 2117, 2805: 469, 3135: 482,
    3315: 947, 3705: 529, 4845: 694, 3003: 2945, 3927: 1033, 4389: 1097, 2310: 113, 2730: 1249,
    3570: 2299, 3990: 199, 4290: 2089, 5610: 3743, 6270: 4099, 6630: 5209, 7410: 4763, 9690: 6233,
    6006: 2887, 7854: 5993, 8778: 6583, 9282: 283, 10374: 8173, 13566: 8137, 14586: 373, 16302: 313,
    21318: 11599, 25194: 19795, 10010: 6343, 13090: 9973, 14630: 12503, 15470: 13063, 17290: 11943, 22610: 13273,
    24310: 19323, 27170: 17631, 35530: 17453, 41990: 20681, 34034: 24183, 38038: 24183, 49742: 45123, 58786: 28971,
    92378: 50807, 15015: 13022, 19635: 14494, 21945: 9874, 23205: 19849, 25935: 19052, 33915: 27032, 36465: 469,
    40755: 15349, 53295: 469, 62985: 53987, 51051: 37616, 57057: 44987, 74613: 1097, 88179: 62794, 138567: 53140,
    85085: 55009, 95095: 867, 124355: 108134, 146965: 70809, 39270: 9353, 43890: 41693, 46410: 16493, 51870: 12169,
    67830: 20149, 72930: 37403, 81510: 71453, 106590: 54233, 125970: 44989, 102102: 24181, 114114: 32917, 149226: 76807,
    176358: 37409, 277134: 244847, 170170: 24933, 190190: 96829, 248710: 91913, 293930: 288583, 461890: 207853, 646646: 632789,
    255255: 87751, 285285: 44987, 373065: 53764, 440895: 62942, 692835: 368912, 969969: 255197, 1616615: 426204,
    510510: 430757, 570570: 375259, 746130: 480593, 881790: 566779, 1385670: 44989, 1939938: 1480363, 3233230: 2469023,
    4849845: 426827, 9699690: 5703499,
}

SCALE = 10**24


def audit_zero_float(src_path: pathlib.Path) -> None:
    forbidden = "fl" + "oat"
    tree = ast.parse(src_path.read_text(encoding="utf-8"), filename=str(src_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == forbidden:
            raise AssertionError(f"Forbidden IEEE-754 literal at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == forbidden:
            raise AssertionError(f"Forbidden IEEE-754 identifier at line {node.lineno}")


def outward_bracket(lo: Fraction, hi: Fraction) -> tuple[Fraction, Fraction]:
    """Outward-rounded rational bracket on denominator SCALE = 10^24 to keep denominators compact."""
    lo_num = (lo.numerator * SCALE) // lo.denominator
    hi_num = -((-hi.numerator * SCALE) // hi.denominator)
    return Fraction(lo_num, SCALE), Fraction(hi_num, SCALE)


def rat_log_bounds_near_one(u: Fraction, terms: int = 16) -> tuple[Fraction, Fraction]:
    assert u > 0
    z = (u - 1) / (u + 1)
    z2 = z * z
    acc = Fraction(0)
    p = z
    for k in range(terms):
        acc += p / (2 * k + 1)
        p *= z2
    rem = abs(p) / ((2 * terms + 1) * (1 - z2))
    return outward_bracket(2 * (acc - rem), 2 * (acc + rem))


LOG2_LO, LOG2_HI = rat_log_bounds_near_one(Fraction(2), 28)
LOG32_LO, LOG32_HI = rat_log_bounds_near_one(Fraction(3, 2), 22)


def rat_log_bounds(x: Fraction) -> tuple[Fraction, Fraction]:
    assert x > 0
    k2 = 0
    u = x
    while u >= 2:
        u /= 2
        k2 += 1
    while u < Fraction(2, 3):
        u *= 2
        k2 -= 1
    k32 = 0
    if u > Fraction(4, 3):
        u *= Fraction(2, 3)
        k32 = 1
    mlo, mhi = rat_log_bounds_near_one(u, 14)
    lo = (k2 * LOG2_LO if k2 >= 0 else k2 * LOG2_HI) + (k32 * LOG32_LO if k32 else 0) + mlo
    hi = (k2 * LOG2_HI if k2 >= 0 else k2 * LOG2_LO) + (k32 * LOG32_HI if k32 else 0) + mhi
    return outward_bracket(lo, hi)


def rat_atan_unit(inv_x: int, terms: int = 18) -> tuple[Fraction, Fraction]:
    x2 = inv_x * inv_x
    acc = Fraction(0)
    p = Fraction(1, inv_x)
    sign = 1
    for k in range(terms):
        acc += sign * p / (2 * k + 1)
        p /= x2
        sign = -sign
    rem = p / (2 * terms + 1)
    return outward_bracket(acc - rem, acc + rem)


def ie_coprime_count(ps: tuple[int, ...], n: int) -> int:
    """Exact N_W(n) = #{1 <= m <= n : gcd(m, W) = 1} via 2^|ps| inclusion-exclusion."""
    total = 0
    for r in range(len(ps) + 1):
        sign = -1 if (r & 1) else 1
        for sub in itertools.combinations(ps, r):
            d = 1
            for p in sub:
                d *= p
            total += sign * (n // d)
    return total


def exact_rho_real_small(W: int, ps: tuple[int, ...]) -> Fraction:
    """Exact rho_real(W) by period scan using palindrome symmetry rho_real(W) = 2 * max r(n)."""
    mask = bytearray([1]) * W
    for p in ps:
        mask[p - 1 :: p] = b"\x00" * (W // p)
    ph = 1
    for p in ps:
        ph *= p - 1
    cur = 0
    mx = 0
    step1 = W - ph
    step0 = -ph
    for b in mask[:-1]:
        cur += step1 if b else step0
        if cur > mx:
            mx = cur
    return Fraction(2 * mx, W)


def is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def main() -> None:
    t0 = time.perf_counter_ns()
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    audit_zero_float(pathlib.Path(__file__).resolve())

    primes8 = (2, 3, 5, 7, 11, 13, 17, 19)
    logp = {p: rat_log_bounds(Fraction(p)) for p in primes8}
    log1p2 = {p: rat_log_bounds(Fraction(p * p + 1, p * p)) for p in primes8}

    # 1. Pure eta_1-free and pi-free 256-wheel optimality proof (Proposition 4.5):
    # C_asymp(W_0) - C_asymp(1) = 2*sum_{p|W_0} (log p)/p + 2*sum_{p|W_0} log(1 + 1/p^2) - log(rho_real(W_0)).
    ps_peak = (2, 3, 5, 7, 11, 13)
    rr_30030 = exact_rho_real_small(30030, ps_peak)
    assert rr_30030 == Fraction(7102, 1001)
    _, log_rr_30030_hi = rat_log_bounds(rr_30030)
    M_30030_lo = (
        2 * sum((logp[p][0] / p for p in ps_peak), Fraction(0))
        + 2 * sum((log1p2[p][0] for p in ps_peak), Fraction(0))
        - log_rr_30030_hi
    )

    max_other_M_hi = Fraction(-100)
    runner_up = None
    trivial_count = 0
    witness_count = 0
    for r in range(len(primes8) + 1):
        for ps in itertools.combinations(primes8, r):
            W = 1
            ph = 1
            for p in ps:
                W *= p
                ph *= p - 1
            if W == 30030:
                continue
            if W in WITNESS_N_STAR:
                witness_count += 1
                n_star = WITNESS_N_STAR[W]
                assert 0 <= n_star < W
                nw = ie_coprime_count(ps, n_star)
                rr_lo = Fraction(2 * (nw * W - ph * n_star), W)
                assert rr_lo >= 1
            else:
                trivial_count += 1
                rr_lo = Fraction(1, 1)
            log_rr_w_lo, _ = rat_log_bounds(rr_lo)
            M_w_hi = (
                2 * sum((logp[p][1] / p for p in ps), Fraction(0))
                + 2 * sum((log1p2[p][1] for p in ps), Fraction(0))
                - log_rr_w_lo
            )
            assert M_w_hi < M_30030_lo, f"Failed strict dominance at W={W}"
            if M_w_hi > max_other_M_hi:
                max_other_M_hi = M_w_hi
                runner_up = W

    assert trivial_count == 111 and witness_count == 144
    assert runner_up == 210
    assert M_30030_lo - max_other_M_hi > Fraction(7563, 10**6)

    top5_expected = [
        (30030, (2, 3, 5, 7, 11, 13), Fraction(7102, 1001)),
        (210, (2, 3, 5, 7), Fraction(106, 35)),
        (2310, (2, 3, 5, 7, 11), Fraction(388, 77)),
        (510510, (2, 3, 5, 7, 11, 13, 17), Fraction(185104, 17017)),
        (2730, (2, 3, 5, 7, 13), Fraction(2252, 455)),
    ]
    for W, ps, exp_rr in top5_expected:
        assert exact_rho_real_small(W, ps) == exp_rr

    a5_lo, a5_hi = rat_atan_unit(5, 20)
    a239_lo, a239_hi = rat_atan_unit(239, 10)
    pi_lo = 4 * (4 * a5_lo - a239_hi)
    pi_hi = 4 * (4 * a5_hi - a239_lo)
    pi4_lo, pi4_hi = pi_lo**4, pi_hi**4
    eta1_lo = Fraction(1332582264900, 10**12)
    eta1_hi = Fraction(1332582293500, 10**12)
    l450_lo, _ = rat_log_bounds(Fraction(450, 1) / pi4_hi)
    _, l450_hi = rat_log_bounds(Fraction(450, 1) / pi4_lo)
    C1_lo = 2 * eta1_lo - l450_hi - 1
    C1_hi = 2 * eta1_hi - l450_lo - 1
    log_rr_30030_lo, _ = rat_log_bounds(rr_30030)
    M_30030_hi = (
        2 * sum((logp[p][1] / p for p in ps_peak), Fraction(0))
        + 2 * sum((log1p2[p][1] for p in ps_peak), Fraction(0))
        - log_rr_30030_lo
    )
    assert Fraction(2435468392068, 10**12) < C1_lo + M_30030_lo
    assert C1_hi + M_30030_hi < Fraction(2435468449289, 10**12)

    # 2. Covering duality j(30,030) = 22 (Lemma 3.1(1)) & exact 36-integer sub-PNT set (Lemma 5.3(2)):
    m30 = bytearray([1]) * 30030
    for p in ps_peak:
        m30[::p] = b"\x00" * (30030 // p)
    ext = m30 + m30
    pref = [0] * (len(ext) + 1)
    s = 0
    for idx, b in enumerate(ext, 1):
        s += b
        pref[idx] = s

    L21 = min(pref[a + 22] - pref[a + 1] for a in range(30030))
    L22 = min(pref[a + 23] - pref[a + 1] for a in range(30030))
    assert L21 == 0 and L22 == 1  # j(30,030) = 22

    expected_sub_pnt = list(range(2, 21)) + list(range(22, 33)) + [36, 41, 42, 46, 47, 48]
    expected_non_sub_pnt = [21, 33, 34, 35, 37, 38, 39, 40, 43, 44, 45]
    got_sub, got_non = [], []
    U30030 = {}
    for k in range(2, 51):
        Uk = max(pref[a + 1 + k] - pref[a + 1] for a in range(30030))
        U30030[k] = Uk
        if k <= 48:
            lk_lo, lk_hi = rat_log_bounds(Fraction(k))
            if Uk * lk_hi < k:
                got_sub.append(k)
            elif Uk * lk_lo > k:
                got_non.append(k)
            else:
                raise AssertionError(f"Unresolved k={k}")
    assert got_sub == expected_sub_pnt
    assert got_non == expected_non_sub_pnt
    assert len(got_sub) == 36 and len(got_non) == 11
    l49_lo, _ = rat_log_bounds(Fraction(49))
    assert U30030[49] == 13 and U30030[49] * l49_lo > 49

    # 3. Complete verification of Theorem 1.2(1) and Lemma 5.3(1) across 1 < y <= 50:
    # (a) Explicit tight k = 4 ({2, 3, 5}) margin: 2 - log 3 > 9/10 = 0.9:
    _, l3_hi = logp[3]
    assert Fraction(2) - l3_hi > Fraction(9, 10)

    # (b) Every k in {2..50} \ {6} satisfies k - 1 >= B*(k)/2 and inf_{y in (k-1, k]} (2y/B*(k) - log y) > 9/10:
    pi_small = [0] * 80
    c_pr = 0
    for m in range(1, 80):
        if is_prime_int(m):
            c_pr += 1
        pi_small[m] = c_pr

    for k in range(2, 51):
        small_branch = max(pi_small[p + k - 1] - pi_small[p - 1] for p in ps_peak)
        B_star = max(U30030[k], small_branch)
        assert 2 * (k - 1) >= B_star
        if k != 6:
            _, lkm1_hi = rat_log_bounds(Fraction(k - 1))
            c_eff_lo = Fraction(2 * (k - 1), B_star) - lkm1_hi
            assert c_eff_lo > Fraction(9, 10), f"Failed > 9/10 at k={k}"
        else:
            # At k = 6 (y in (5, 6]), B*(6) = 4 occurs ONLY when p_1 = 2 and x + y >= 7 ({2,3,5,7});
            # every non-{2,3,5,7} configuration on y in (5, 6] has count <= 3:
            non_2357_count = max(
                U30030[6],
                max(pi_small[p + 5] - pi_small[p - 1] for p in (3, 5, 7, 11, 13)),
            )
            assert B_star == 4 and non_2357_count == 3
            _, l5_hi_local = logp[5]
            assert Fraction(10, 3) - l5_hi_local > Fraction(9, 10)

    # (c) x = 0 shift S(0, y) > 3/2 > 9/10 across (1, 60] and x > 1.9685 under S(x, y) < 9/10:
    l5_lo, l5_hi = logp[5]
    xi1_lo = Fraction(5, 2) - l5_hi
    xi1_hi = Fraction(5, 2) - l5_lo
    assert Fraction(8905620875, 10**10) < xi1_lo and xi1_hi < Fraction(8905620876, 10**10)
    max_gap_09 = Fraction(10, 3) * (Fraction(9, 10) - xi1_lo)
    assert Fraction(2) - max_gap_09 > Fraction(19685, 10000)

    for n in range(1, 61):
        pin = max(1, pi_small[n])
        assert 2 * n > pin
        _, ln_hi = rat_log_bounds(Fraction(n))
        s0_lo = Fraction(2 * n, pin) - ln_hi
        assert s0_lo > Fraction(3, 2) > Fraction(9, 10) > xi1_hi

    elapsed_ms = (time.perf_counter_ns() - t0) // 1_000_000
    print(f"ALL ZERO-FLOAT PASS 52 CHECKS PASSED in {elapsed_ms} ms!")
    print("  1. eta_1-free & pi-free 256-wheel optimality verified (111 trivial + 144 IE witnesses; gap > +7563/10^6)")
    print(f"  2. j(30,030) = 22 and exact sub-PNT integers on [2..48] verified ({len(got_sub)} true, {len(got_non)} false)")
    print("  3. Complete 1 < y <= 50 cluster audit (2 - log 3 > 9/10, all k != 6 > 9/10, x = 0 > 3/2) verified.")


if __name__ == "__main__":
    main()
