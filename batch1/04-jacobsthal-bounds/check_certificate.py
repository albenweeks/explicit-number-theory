"""Independent upper-bound proof-DAG checker for h(x) and H(x).
Python 3 standard library only; no NumPy or native solver code.

Usage:
  python3 check_certificate.py certificates/upper_bounds_1_to_434.json

Supports:
  - Schema 1: single-H explicit prime-list certificates for h(H).
  - Schema 2: unified multi-root proof DAGs certifying BOTH the primorial
    Jacobsthal function h(x) = j(P_x) AND the maximum Jacobsthal function
    H(x) = max_{omega(m) = x} j(m) over all integers m >= 2 with x distinct
    prime factors, for every 1 <= x <= max_H.

Every exact_period leaf is recomputed independently from scratch using
math.gcd and a cyclic sliding sum over [0, Q), with Q <= 1,155.
"""
from decimal import Context, Decimal, ROUND_CEILING
import json
import math
import sys
import time
from pathlib import Path


def need(ok, message):
    if not ok:
        raise ValueError(message)


def first_primes(count):
    primes = []
    candidate = 2
    while len(primes) < count:
        if all(candidate % p for p in primes if p * p <= candidate):
            primes.append(candidate)
        candidate += 1
    return primes


def exact_extrema_cached(pp_tuple, n, alive_cache, window_cache):
    if pp_tuple not in alive_cache:
        period = math.prod(pp_tuple)
        alive = [int(math.gcd(a, period) == 1) for a in range(period)]
        alive_cache[pp_tuple] = (period, sum(alive), alive)
    period, phi_period, alive = alive_cache[pp_tuple]
    q, r = divmod(n, period)
    wkey = (pp_tuple, r)
    if wkey not in window_cache:
        if r == 0:
            window_cache[wkey] = (0, 0)
        else:
            value = sum(alive[:r])
            lo = hi = value
            for a in range(period):
                value += alive[(a + r) % period] - alive[a]
                if value < lo:
                    lo = value
                if value > hi:
                    hi = value
            window_cache[wkey] = (lo, hi)
    lo, hi = window_cache[wkey]
    full = q * phi_period
    return full + lo, full + hi


def resolve_node_primes(node, odd_primes, max_h):
    has_prefix = 'prefix' in node
    has_primes = 'primes' in node
    need(has_prefix ^ has_primes, 'Node must specify exactly one of prefix or primes')
    if has_prefix:
        h = node['prefix']
        need(isinstance(h, int) and 1 <= h <= max_h, 'Invalid prefix index')
        return odd_primes[:h - 1]
    pp = node['primes']
    need(isinstance(pp, list) and all(isinstance(p, int) for p in pp), 'Invalid primes list')
    need(pp == sorted(set(pp)) and all(p in odd_primes for p in pp), 'Invalid prime subset')
    return pp


def verify(cert):
    schema = cert.get('schema')
    need(schema in (1, 2), f'Unsupported certificate schema: {schema}')

    if schema == 1:
        max_h = cert['H']
        need(isinstance(max_h, int) and max_h >= 2, 'Invalid H')
        all_primes = first_primes(max_h)
    else:
        max_h = cert['max_H']
        need(isinstance(max_h, int) and max_h >= 1, 'Invalid max_H')
        all_primes = first_primes(2 * max_h)

    odd_primes = all_primes[1:max_h]
    nodes = cert['nodes']
    need(isinstance(nodes, list) and len(nodes) >= 1, 'Empty node list')

    alive_cache = {}
    window_cache = {}
    leaf_keys = set()
    periods = set()
    resolved_primes = []

    for i, node in enumerate(nodes):
        if schema == 1:
            need('primes' in node and 'prefix' not in node, 'Schema 1 requires primes list')
        pp = resolve_node_primes(node, odd_primes, max_h)
        resolved_primes.append(pp)

        n = node['length']
        v = node['value']
        k = node['kind']
        need(isinstance(n, int) and n >= 0, f'Invalid length at node {i}')
        need(isinstance(v, int) and 0 <= v <= n, f'Invalid value at node {i}')
        need(k in ('L', 'U', 'LH'), f'Invalid kind at node {i}')
        if schema == 1:
            need(k in ('L', 'U'), 'Schema 1 supports L and U nodes only')

        rule = node['rule']
        ids = node.get('children', [])
        need(isinstance(ids, list) and all(isinstance(j, int) and 0 <= j < i for j in ids),
             f'Forward or invalid child reference at node {i}')

        if rule == 'trivial':
            need(k in ('L', 'U') and len(ids) == 0, 'Invalid trivial node')
            need(v == (0 if k == 'L' else n), f'Invalid trivial bound at node {i}')

        elif rule == 'exact_period':
            need(k in ('L', 'U') and len(ids) == 0, 'Invalid exact_period node')
            pp_tuple = tuple(pp)
            lo, hi = exact_extrema_cached(pp_tuple, n, alive_cache, window_cache)
            need(v <= lo if k == 'L' else v >= hi, f'False exact-period bound at node {i}')
            leaf_keys.add((pp_tuple, n))
            periods.add(math.prod(pp_tuple))

        elif rule == 'monotonic':
            need(k in ('L', 'U') and len(ids) == 1, f'Invalid monotonic node {i}')
            child = nodes[ids[0]]
            need(resolved_primes[ids[0]] == pp and child['kind'] == k,
                 f'Mismatched monotonic child at node {i}')
            if k == 'L':
                need(child['length'] <= n and child['value'] >= v,
                     f'Invalid L monotonicity at node {i}')
            else:
                need(child['length'] >= n and child['value'] <= v,
                     f'Invalid U monotonicity at node {i}')

        elif rule == 'divisor_monotone':
            need(schema == 2 and k in ('L', 'U') and len(ids) == 1,
                 f'Invalid divisor_monotone node {i}')
            child = nodes[ids[0]]
            child_pp = resolved_primes[ids[0]]
            need(child['kind'] == k and child['length'] == n,
                 f'Mismatched divisor_monotone child at node {i}')
            if k == 'L':
                need(set(pp).issubset(child_pp) and v <= child['value'],
                     f'Invalid L divisor monotonicity at node {i}')
            else:
                need(set(child_pp).issubset(pp) and v >= child['value'],
                     f'Invalid U divisor monotonicity at node {i}')

        elif rule == 'delete_prime':
            p = node.get('prime')
            need(k in ('L', 'U') and p in pp and len(ids) == 2,
                 f'Invalid prime deletion at node {i}')
            a, b = nodes[ids[0]], nodes[ids[1]]
            sub = [q for q in pp if q != p]
            need(resolved_primes[ids[0]] == sub and resolved_primes[ids[1]] == sub,
                 f'Wrong child prime subset at node {i}')
            need(a['kind'] == k and a['length'] == n, f'Wrong main deletion child at node {i}')
            expected_b_kind = 'U' if k == 'L' else 'L'
            expected_b_len = (n + p - 1) // p if k == 'L' else n // p
            need(b['kind'] == expected_b_kind and b['length'] == expected_b_len,
                 f'Wrong removal child at node {i}')
            diff = a['value'] - b['value']
            need(v <= diff if k == 'L' else v >= diff,
                 f'Invalid deletion inequality at node {i}')

        elif rule == 'tail_deletion':
            # Certifies min_{omega(m)=x} L_{lcm(rad_odd(m), Q_x)}(n) >= v via Lemma 2.3:
            # L_{Q_x}(n) - sum_{j=1}^x U_{Q_x}(ceil(n / p_{x+j})) >= v
            need(schema == 2 and k == 'LH' and 'prefix' in node,
                 f'Invalid tail_deletion node {i}')
            x = node['prefix']
            need(len(ids) == 1 + x, f'tail_deletion at x={x} requires 1 + x children')
            base_child = nodes[ids[0]]
            need(base_child['kind'] == 'L' and resolved_primes[ids[0]] == pp
                 and base_child['length'] == n,
                 f'Wrong base L child in tail_deletion at node {i}')
            loss = 0
            for j in range(1, x + 1):
                p_extra = all_primes[x + j - 1]  # p_{x+j} (0-indexed: all_primes[0] = p_1 = 2)
                rem_child = nodes[ids[j]]
                expected_len = (n + p_extra - 1) // p_extra
                need(rem_child['kind'] == 'U' and resolved_primes[ids[j]] == pp
                     and rem_child['length'] == expected_len,
                     f'Wrong extra-prime U child j={j} at node {i}')
                loss += rem_child['value']
            need(v <= base_child['value'] - loss,
                 f'Invalid tail_deletion inequality at node {i}')

        elif rule == 'omega_monotone':
            # H(x) <= H(y) for 1 <= x <= y: if m has x distinct prime factors, adjoining
            # y - x primes not dividing m produces m' with omega(m') = y and m | m',
            # so j(m) <= j(m') <= H(y).
            need(schema == 2 and k == 'LH' and 'prefix' in node and len(ids) == 1,
                 f'Invalid omega_monotone node {i}')
            child = nodes[ids[0]]
            need(child['kind'] == 'LH' and 'prefix' in child,
                 f'Invalid omega_monotone child at node {i}')
            need(node['prefix'] <= child['prefix'] and child['length'] == n
                 and v <= child['value'],
                 f'Violated omega monotonicity at node {i}')

        else:
            raise ValueError(f'Unknown proof rule: {rule}')

    if schema == 1:
        root = cert['root']
        need(isinstance(root, int) and 0 <= root < len(nodes), 'Missing root')
        top = nodes[root]
        need(top['kind'] == 'L' and resolved_primes[root] == odd_primes and top['value'] >= 1,
             'Root fails to guarantee a survivor')
        need(top['length'] >= 1 and cert['upper_bound'] == 2 * top['length'],
             'Wrong conversion to ordinary gap')
        return dict(
            schema=1,
            H=max_h,
            upper_bound=cert['upper_bound'],
            nodes=len(nodes),
            exact_assertions=len(leaf_keys),
            distinct_window_checks=len(window_cache),
            largest_leaf_period=max(periods, default=1),
        )

    roots = cert.get('roots')
    need(isinstance(roots, list) and len(roots) == max_h,
         'Schema 2 requires roots list covering every x in 1..max_H')
    h_bounds = {}
    H_bounds = {}
    for idx, entry in enumerate(roots, start=1):
        need(entry.get('x') == idx, f'Missing or out-of-order root entry for x={idx}')
        expected_pp = odd_primes[:idx - 1]

        hr_id = entry.get('h_root')
        hub = entry.get('h_upper_bound')
        need(isinstance(hr_id, int) and 0 <= hr_id < len(nodes), f'Invalid h_root at x={idx}')
        htop = nodes[hr_id]
        need(htop['kind'] == 'L' and resolved_primes[hr_id] == expected_pp,
             f'h_root {idx} has wrong kind or prime set')
        need(htop['length'] >= 1 and htop['value'] >= 1 and hub == 2 * htop['length'],
             f'Invalid h_upper_bound conversion at x={idx}')
        h_bounds[idx] = hub

        Hr_id = entry.get('H_root')
        Hub = entry.get('H_upper_bound')
        need(isinstance(Hr_id, int) and 0 <= Hr_id < len(nodes), f'Invalid H_root at x={idx}')
        Htop = nodes[Hr_id]
        need(Htop['kind'] == 'LH' and Htop.get('prefix') == idx,
             f'H_root {idx} has wrong kind or prefix')
        need(Htop['length'] >= 1 and Htop['value'] >= 1 and Hub == 2 * Htop['length'],
             f'Invalid H_upper_bound conversion at x={idx}')
        H_bounds[idx] = Hub

    # Verify exact integer envelopes of Lemma 4.1 across 1 <= x <= max_H:
    for idx in range(1, max_h + 1):
        px = all_primes[idx - 1]
        uh = h_bounds[idx]
        uH = H_bounds[idx]
        need(2 * uh <= px * px, f'Violated 2*U_h(x) <= p_x^2 at x={idx}')
        need(9 * uH <= 10 * px * px, f'Violated 9*U_H(x) <= 10*p_x^2 at x={idx}')
        need(uh <= 2 * idx * idx, f'Violated U_h(x) <= 2*x^2 at x={idx}')
        need(uH <= 6 * idx * idx, f'Violated U_H(x) <= 6*x^2 at x={idx}')
        need(uH <= 4 * idx * idx * idx, f'Violated U_H(x) <= 4*x^3 at x={idx}')
        if idx >= 2:
            need(uH <= 2 * idx * idx * idx, f'Violated sharp U_H(x) <= 2*x^3 at x={idx}')
        if 6 <= idx <= 13:
            need(uH <= 4 * idx * idx, f'Violated U_H(x) <= 4*x^2 at x={idx}')
        if idx >= 5:
            need(5 * uH <= 4 * px * px, f'Violated 5*U_H(x) <= 4*p_x^2 at x={idx}')
            need(625 * uH * uH <= 16 * (px ** 5), f'Violated 625*U_H(x)^2 <= 16*p_x^5 at x={idx}')
        if idx >= 5:
            need(64 * (uH ** 5) <= (px ** 11), f'Violated 64*U_H(x)^5 <= p_x^11 at x={idx}')
            need(uH * uH <= 4 * (idx ** 5), f'Violated U_H(x)^2 <= 4*x^5 at x={idx}')
            need((uH ** 5) <= 32 * (idx ** 11), f'Violated sharp pure-power U_H(x)^5 <= 32*x^11 at x={idx}')
            need(9 * (px + 1) * (uH ** 4) <= 256 * (px ** 8), f'Violated log-damped s*>=2 integer envelope at x={idx}')
            need((9 ** 5) * ((px + 1) ** 5) * ((100 * uH) ** 20) <= (16 ** 5) * (62 ** 20) * (px ** 44), f'Violated log-damped 11/5 (0.62) integer envelope at x={idx}')
            need(9 * (px + 1) * ((1000 * uH) ** 4) <= 16 * (371 ** 4) * (px ** 10), f'Violated log-damped 5/2 integer envelope at x={idx}')
            need(729 * ((px + 1) ** 3) * (uH ** 8) <= 4096 * (3 ** 8) * (px ** 16), f'Violated theta=7/4 s*>=2 integer envelope at x={idx}')
        if idx >= 7:
            need(64 * uH * uH <= (px ** 5), f'Violated 64*U_H(x)^2 <= p_x^5 at x={idx}')
            need(((1000 * uH) ** 5) <= (244 ** 5) * (px ** 11), f'Violated (1000*U_H(x))^5 <= 244^5*p_x^11 (0.244) at x={idx}')
            need(9 * (px + 1) * ((1000 * uH) ** 4) <= 16 * (186 ** 4) * (px ** 10), f'Violated log-damped 5/2 (0.186) integer envelope at x={idx}')

    return dict(
        schema=2,
        min_x=1,
        max_x=max_h,
        integer_envelope_checks_passed=True,
        certified_count=len(h_bounds),
        h_1_bound=h_bounds[1],
        h_50_bound=h_bounds.get(50),
        h_100_bound=h_bounds.get(100),
        h_434_bound=h_bounds.get(max_h),
        H_1_bound=H_bounds[1],
        H_24_bound=H_bounds.get(24),
        H_50_bound=H_bounds.get(50),
        H_100_bound=H_bounds.get(100),
        H_434_bound=H_bounds.get(max_h),
        nodes=len(nodes),
        exact_assertions=len(leaf_keys),
        distinct_window_checks=len(window_cache),
        largest_leaf_period=max(periods, default=1),
        h_bounds=h_bounds,
        H_bounds=H_bounds,
    )


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('Usage: python3 check_certificate.py <certificate.json>')
    start_ns = time.perf_counter_ns()
    summary = verify(json.loads(Path(sys.argv[1]).read_text()))
    _ctx = Context(prec=28, rounding=ROUND_CEILING)
    summary['verification_seconds'] = str(_ctx.quantize(_ctx.divide(Decimal(time.perf_counter_ns() - start_ns), Decimal(10 ** 9)), Decimal('1e-6')))
    summary.pop('h_bounds', None)
    summary.pop('H_bounds', None)
    print(json.dumps(summary, indent=2))
