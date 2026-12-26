#!/usr/bin/env python3
"""Hermetic pure-stdlib exact verification for efx-four-agents-pareto-monotone.

Independently checks in exact integer and rational arithmetic (zero floats):
1. Complete enumeration of all 4^7 = 16,384 complete allocations of the 7 items
   a..g across 4 agents under both the restricted additive profile B7 and its
   strictly positive 2-level scaling B7_pos (100*p_g if wanted, 1 if unwanted):
   - exact counts of EFX0 allocations, EFX+ allocations, Pareto-floor-meeting
     allocations, Pareto-monotone EFX0 completions (0 for both), and
     Pareto-monotone EFX+ completions (4 for B7, 0 for B7_pos).
2. Direct verification of the partial starting split b7Start (EFX0, unenvied
   pool {e}, floors 10, 12, 6, 8 and 1000, 1200, 600, 800), the complete EFX0
   witness ({a,e,g}, {f}, {b}, {c,d}) with own values (9, 12, 10, 5), and the
   Pareto-monotone EFX+ witness ({b,e}, {f}, {c,g}, {a,d}) with own values
   (19, 12, 6, 8) plus its exact EFX0 violation (agent 2 removes zero-valued e
   from agent 0's bundle {b,e} to see value 10 > 6).
3. Direct verification of the unwanted-item padded start b7PaddedStart(k) for
   k = 1..8 (m = 8..15): disjointness, pool = {e}, EFX0, and unenvied pool.
4. Direct verification of the exponential perturbation v'(i, g) = v(i, g) +
   eps * 2^g on B7 with delta = 1 and eps = 1/(2^7 + 1) = 1/129: strict
   positivity, 128 distinct bundle values per agent (0 collisions across 4
   agents), and backward transfer of EFX0 and unenvied-pool status.
"""

from __future__ import annotations

# Standard Library
from fractions import Fraction
from itertools import product
from pathlib import Path

# First Party
from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent

PRICES = (3, 10, 5, 5, 9, 12, 1)  # a=0, b=1, c=2, d=3, e=4, f=5, g=6
WANTED = (
    frozenset({1, 3, 4}),        # agent 0: {b, d, e}
    frozenset({2, 4, 5}),        # agent 1: {c, e, f}
    frozenset({0, 1, 2, 6}),     # agent 2: {a, b, c, g}
    frozenset({0, 3, 5}),        # agent 3: {a, d, f}
)
START = (
    frozenset({1}),       # X_0 = {b}
    frozenset({5}),       # X_1 = {f}
    frozenset({2, 6}),    # X_2 = {c, g}
    frozenset({0, 3}),    # X_3 = {a, d}
)


def b7_val(i: int, g: int) -> int:
    return PRICES[g] if g in WANTED[i] else 0


def b7_pos_val(i: int, g: int) -> int:
    return 100 * PRICES[g] if g in WANTED[i] else 1


def bundle_val(val_fn, i: int, bundle: frozenset[int] | set[int]) -> int | Fraction:
    return sum((val_fn(i, g) for g in bundle), 0)


def is_efx0(val_fn, bundles: tuple[frozenset[int], ...]) -> bool:
    n = len(bundles)
    own = [bundle_val(val_fn, i, bundles[i]) for i in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            bj = bundles[j]
            if not bj:
                continue
            tot_ij = bundle_val(val_fn, i, bj)
            for g in bj:
                if tot_ij - val_fn(i, g) > own[i]:
                    return False
    return True


def is_efx_plus(val_fn, bundles: tuple[frozenset[int], ...]) -> bool:
    n = len(bundles)
    own = [bundle_val(val_fn, i, bundles[i]) for i in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            bj = bundles[j]
            if not bj:
                continue
            tot_ij = bundle_val(val_fn, i, bj)
            for g in bj:
                if val_fn(i, g) > 0 and tot_ij - val_fn(i, g) > own[i]:
                    return False
    return True


def is_unenvied_pool(val_fn, bundles: tuple[frozenset[int], ...], pool_set: set[int]) -> bool:
    n = len(bundles)
    for i in range(n):
        own_i = bundle_val(val_fn, i, bundles[i])
        for g in pool_set:
            if val_fn(i, g) > own_i:
                return False
    return True


def enumerate_complete_profile(val_fn, floors: tuple[int, ...]) -> dict[str, int]:
    total = 0
    efx0_cnt = 0
    efx_plus_cnt = 0
    floors_cnt = 0
    efx0_floors = 0
    efx_plus_floors = 0

    for assign in product(range(4), repeat=7):
        total += 1
        b_lists: list[list[int]] = [[], [], [], []]
        for g, owner in enumerate(assign):
            b_lists[owner].append(g)
        bundles = tuple(frozenset(bl) for bl in b_lists)
        own = [bundle_val(val_fn, i, bundles[i]) for i in range(4)]
        meets_floors = all(own[i] >= floors[i] for i in range(4))
        if meets_floors:
            floors_cnt += 1
        ok0 = is_efx0(val_fn, bundles)
        okp = True if ok0 else is_efx_plus(val_fn, bundles)
        if ok0:
            efx0_cnt += 1
            if meets_floors:
                efx0_floors += 1
        if okp:
            efx_plus_cnt += 1
            if meets_floors:
                efx_plus_floors += 1

    return {
        'total': total,
        'efx0': efx0_cnt,
        'efx_plus': efx_plus_cnt,
        'floors': floors_cnt,
        'efx0_floors': efx0_floors,
        'efx_plus_floors': efx_plus_floors,
    }


def main() -> None:
    em = Emitter(HERE / 'numbers.json')

    # 1. Verify starting split b7Start under B7 and B7_pos
    start_pool = set(range(7)) - set().union(*START)
    assert start_pool == {4}
    assert sum(len(b) for b in START) == 6
    b7_floors = tuple(bundle_val(b7_val, i, START[i]) for i in range(4))
    pos_floors = tuple(bundle_val(b7_pos_val, i, START[i]) for i in range(4))
    assert b7_floors == (10, 12, 6, 8)
    assert pos_floors == (1000, 1200, 600, 800)
    assert is_efx0(b7_val, START) and is_unenvied_pool(b7_val, START, start_pool)
    assert is_efx0(b7_pos_val, START) and is_unenvied_pool(b7_pos_val, START, start_pool)
    em.check('b7_start_efx0_and_unenvied', True)

    # 2. Complete enumeration of all 4^7 = 16,384 partitions under B7 and B7_pos
    res_b7 = enumerate_complete_profile(b7_val, b7_floors)
    res_pos = enumerate_complete_profile(b7_pos_val, pos_floors)
    assert res_b7['total'] == 16384 and res_pos['total'] == 16384
    assert res_b7['efx0_floors'] == 0
    assert res_pos['efx0_floors'] == 0 and res_pos['efx_plus_floors'] == 0
    assert res_b7['efx0'] > 0 and res_b7['efx_plus_floors'] > 0
    assert res_pos['efx0'] == res_pos['efx_plus']
    em.check('exhaustive_16384_partitions_b7_and_pos', True)

    em.emit('total_partitions', res_b7['total'], note='All 4^7 complete partitions of 7 items among 4 agents')
    em.emit('b7_efx0_count', res_b7['efx0'], note='Complete EFX0 allocations of B7')
    em.emit('b7_efxplus_count', res_b7['efx_plus'], note='Complete EFX+ allocations of B7')
    em.emit('b7_floors_count', res_b7['floors'], note='Complete allocations of B7 meeting all four starting floors (10,12,6,8)')
    em.emit('b7_efx0_floors_count', res_b7['efx0_floors'], note='Pareto-monotone complete EFX0 completions of b7Start under B7')
    em.emit('b7_efxplus_floors_count', res_b7['efx_plus_floors'], note='Pareto-monotone complete EFX+ completions of b7Start under B7')
    em.emit('pos_efx0_count', res_pos['efx0'], note='Complete EFX0 (= EFX+) allocations of strictly positive scaling B7_pos')
    em.emit('pos_efxplus_count', res_pos['efx_plus'], note='Complete EFX+ allocations of strictly positive scaling B7_pos')
    em.emit('pos_floors_count', res_pos['floors'], note='Complete allocations of B7_pos meeting all four starting floors (1000,1200,600,800)')
    em.emit('pos_efx0_floors_count', res_pos['efx0_floors'], note='Pareto-monotone complete EFX0 completions of b7Start under B7_pos')
    em.emit('pos_efxplus_floors_count', res_pos['efx_plus_floors'], note='Pareto-monotone complete EFX+ completions of b7Start under B7_pos')

    # 3. Verify explicit named witnesses for Theorem 2 (C2)
    w_efx0 = (frozenset({0, 4, 6}), frozenset({5}), frozenset({1}), frozenset({2, 3}))
    assert sum(len(b) for b in w_efx0) == 7 and len(set().union(*w_efx0)) == 7
    assert is_efx0(b7_val, w_efx0)
    w_efx0_vals = tuple(bundle_val(b7_val, i, w_efx0[i]) for i in range(4))
    assert w_efx0_vals == (9, 12, 10, 5)

    w_efxplus = (frozenset({1, 4}), frozenset({5}), frozenset({2, 6}), frozenset({0, 3}))
    assert sum(len(b) for b in w_efxplus) == 7 and len(set().union(*w_efxplus)) == 7
    assert is_efx_plus(b7_val, w_efxplus)
    assert not is_efx0(b7_val, w_efxplus)
    w_efxplus_vals = tuple(bundle_val(b7_val, i, w_efxplus[i]) for i in range(4))
    assert w_efxplus_vals == (19, 12, 6, 8)
    assert all(w_efxplus_vals[i] >= b7_floors[i] for i in range(4))
    # Explicit EFX0 violation: agent 2 removes item e=4 (value 0 to agent 2) from Y_0={b,e}
    assert b7_val(2, 4) == 0
    assert bundle_val(b7_val, 2, w_efxplus[0] - {4}) == 10 > w_efxplus_vals[2]
    em.check('named_c2_witnesses_verified', True)
    em.emit('w_efxplus_a0_val', w_efxplus_vals[0], note='Agent 0 own value in Pareto-monotone EFX+ witness ({b,e},{f},{c,g},{a,d})')

    # 3a. Verify complete EFX0 witness on B7 lexicographically exceeding (10,12,6,8)
    w_lex = (frozenset({1}), frozenset({5}), frozenset({0, 2, 6}), frozenset({3, 4}))
    assert sum(len(b) for b in w_lex) == 7 and len(set().union(*w_lex)) == 7
    assert is_efx0(b7_val, w_lex)
    w_lex_vals = tuple(bundle_val(b7_val, i, w_lex[i]) for i in range(4))
    assert w_lex_vals == (10, 12, 9, 5)
    assert w_lex_vals > b7_floors
    em.check('b7_lex_exceeding_efx0_witness_verified', True)

    # 3b. Exhaustive audit of all 4 floor-meeting partitions under B7 and B7_pos
    def efx0_violations(val_fn, bundles: tuple[frozenset[int], ...]) -> list[tuple[int, int, int, int, int]]:
        own = [bundle_val(val_fn, i, bundles[i]) for i in range(4)]
        out = []
        for i in range(4):
            for j in range(4):
                if i == j:
                    continue
                tot_ij = bundle_val(val_fn, i, bundles[j])
                for g in sorted(bundles[j]):
                    if tot_ij - val_fn(i, g) > own[i]:
                        out.append((i, j, g, val_fn(i, g), tot_ij - val_fn(i, g)))
        return out

    b7_floor_allocs = set()
    pos_floor_allocs = set()
    for assign in product(range(4), repeat=7):
        bs = tuple(frozenset(g for g in range(7) if assign[g] == i) for i in range(4))
        if all(bundle_val(b7_val, i, bs[i]) >= b7_floors[i] for i in range(4)):
            b7_floor_allocs.add(bs)
        if all(bundle_val(b7_pos_val, i, bs[i]) >= pos_floors[i] for i in range(4)):
            pos_floor_allocs.add(bs)
    expected_insertions = [
        tuple(START[i] | ({4} if i == target else frozenset()) for i in range(4))
        for target in range(4)
    ]
    assert b7_floor_allocs == set(expected_insertions)
    assert pos_floor_allocs == set(expected_insertions)
    expected_viols_b7 = [
        (2, 0, 4, 0, 10),
        (3, 1, 4, 0, 12),
        (1, 2, 6, 0, 14),
        (0, 3, 0, 0, 14),
    ]
    expected_viols_pos = [
        (2, 0, 4, 1, 1000),
        (3, 1, 4, 1, 1200),
        (1, 2, 6, 1, 1400),
        (0, 3, 0, 1, 1400),
    ]
    for target, alloc in enumerate(expected_insertions):
        assert efx0_violations(b7_val, alloc) == [expected_viols_b7[target]]
        assert efx0_violations(b7_pos_val, alloc) == [expected_viols_pos[target]]
        assert is_efx_plus(b7_val, alloc)
        assert not is_efx_plus(b7_pos_val, alloc)
    em.check('floor_partitions_unique_violation_b7_and_pos', True)
    em.emit('w_efxplus_a1_val', bundle_val(b7_val, 1, expected_insertions[1][1]), note='Agent 1 own value when placing e into X*_1 under B7')
    em.emit('pos_e0_a0_val', bundle_val(b7_pos_val, 0, expected_insertions[0][0]), note='Agent 0 own value when placing e into X*_0 under B7_pos')
    em.emit('pos_e1_a1_val', bundle_val(b7_pos_val, 1, expected_insertions[1][1]), note='Agent 1 own value when placing e into X*_1 under B7_pos')
    em.emit('pos_e2_a2_val', bundle_val(b7_pos_val, 2, expected_insertions[2][2]), note='Agent 2 own value when placing e into X*_2 under B7_pos')
    em.emit('pos_e3_a3_val', bundle_val(b7_pos_val, 3, expected_insertions[3][3]), note='Agent 3 own value when placing e into X*_3 under B7_pos')

    # 4. Verify unwanted-item padding b7PaddedStart(k) for k = 1..8 (m = 8..15)
    pad_max_k = 8
    last_m_pad = 7
    for k in range(1, pad_max_k + 1):
        m_pad = 7 + k
        def pad_val(i: int, g: int) -> int:
            return b7_val(i, g) if g < 7 else 0
        pad_start = (
            START[0],
            START[1],
            START[2] | frozenset(range(7, m_pad)),
            START[3],
        )
        pad_pool = set(range(m_pad)) - set().union(*pad_start)
        assert pad_pool == {4}
        assert sum(len(b) for b in pad_start) == m_pad - 1
        assert is_efx0(pad_val, pad_start)
        assert is_unenvied_pool(pad_val, pad_start, pad_pool)
        last_m_pad = m_pad
    em.check('padded_starts_k1_to_k8', True)
    em.emit('pad_max_k', pad_max_k, note='input_param: maximum padding count k tested directly in compute.py')
    em.emit('pad_max_m', last_m_pad, note='Maximum padded item count m = 7 + k verified directly')

    # 5. Verify exact exponential tie-breaking perturbation on B7 (delta=1, eps=1/129)
    delta = Fraction(1)
    eps = delta / Fraction(2 ** 7 + 1)
    assert eps == Fraction(1, 129)
    def pert_val(i: int, g: int) -> Fraction:
        return Fraction(b7_val(i, g)) + eps * Fraction(2 ** g)

    distinct_per_agent = []
    for i in range(4):
        vals_seen: set[Fraction] = set()
        for mask in range(1 << 7):
            s = frozenset(g for g in range(7) if (mask >> g) & 1)
            vals_seen.add(bundle_val(pert_val, i, s))
        assert len(vals_seen) == 128
        distinct_per_agent.append(len(vals_seen))
    assert all(pert_val(i, g) > 0 for i in range(4) for g in range(7))
    assert is_efx0(pert_val, START) and is_unenvied_pool(pert_val, START, {4})
    em.check('perturbation_128_distinct_bundles_per_agent', True)
    em.emit('b7_subsets_per_agent', min(distinct_per_agent), note='Distinct perturbed bundle values 2^7 = 128 verified per agent on B7')
    em.emit('b7_pert_denom', eps.denominator, note='Exact denominator 2^7 + 1 = 129 of perturbation epsilon = 1/129 on B7')

    em.save()


if __name__ == '__main__':
    main()
