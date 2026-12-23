"""Finite verifier for the two three-bit tasks. Python 3.10+, no dependencies."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement

WORDS = range(8)
FULL = 255
MASKS = range(128)  # Identify a bit with its complement by making its value at 7 zero.
PROBES = tuple(sum(1 << i for i in WORDS if (i >> j) & 1) for j in range(3))
TASKS = ((23, 30, 106, 120), (23, 30, 105, 120))
EXAMPLE = (79, 93)


@cache
def depth(f, domain):
    """Exact decision depth of f on the words still possible."""
    if (f & domain) in (0, domain):
        return 0
    return 1 + min(
        max(depth(f, domain & b), depth(f, domain & ~b))
        for b in PROBES
        if (domain & b) not in (0, domain)
    )


def reads_in_one(f, domain):
    # An independent check of the intervention threshold. One probe permits
    # a constant, a coordinate, or its complement on the current domain.
    return any((f ^ g) & domain == 0 for g in (0, FULL, *PROBES, *(FULL ^ b for b in PROBES)))


def cheapest(cost, records):
    return min(cost[h] for h in records)


def pareto(vectors):
    distinct = set(vectors)
    return sorted(
        v for v in distinct
        if not any(u != v and all(x <= y for x, y in zip(u, v)) for u in distinct)
    )


def solve(task, t, candidates):
    budgets = [tuple(t[h][f] for f in task) for h in MASKS]
    cost = [sum(row) for row in budgets]
    base = min(cost)
    optima = [h for h in MASKS if cost[h] == base]
    merged = {
        (i, j): cheapest(cost, [h for h in MASKS if ((h >> i) ^ (h >> j)) & 1 == 0])
        for i, j in combinations(WORDS, 2)
    }
    hard = {g: {h for h in MASKS if t[h][g] >= 2} for g in MASKS}
    # None means infeasible, including constants and raw literals.
    single = {g: cheapest(cost, hard[g]) if hard[g] else None for g in MASKS}
    eligible = [g for g in candidates if single[g] == base]
    joint = {
        (g, k): cheapest(cost, hard[g] & hard[k])
        for g, k in combinations(eligible, 2)
    }
    best = max(joint.values())
    winners = [pair for pair in joint if joint[pair] == best]
    counts = dict(sorted(Counter(joint.values()).items()))
    small = [h for h in MASKS if cost[h] <= base + 1]
    print("Tasks", task)
    print("Pareto budgets", pareto(budgets))
    print("Baseline", base, "optimal records", optima)
    print("Records costing at most six", small)
    print("Singleton exclusions", [g for g in candidates if g not in eligible])
    print("Joint prices and counts", counts)
    print("Maximum", best, "example", EXAMPLE, "maximizing pairs", len(winners))
    print("Prices by record for the example, through total cost six")
    for h in small:
        print(h, budgets[h], tuple(t[h][g] for g in EXAMPLE))
    assert base == 5 and optima == [45, 75]
    assert [g for g in candidates if g not in eligible] == [7, 14, 31, 112]
    assert len(eligible) == 52 and len(joint) == 1326
    assert EXAMPLE in winners and 60 in (hard[79] & hard[93]) and cost[60] == best
    if task == TASKS[0]:
        assert counts == {5: 1290, 6: 31, 7: 5}
    else:
        assert counts == {5: 1290, 6: 36}
    # Alternative challenges remove the fibre-size constraint. In the last
    # version an eligible question cannot simply name an optimal saved bit.
    unasked = [g for g in MASKS if g not in task and single[g] == base]
    variants = {
        "all unasked": unasked,
        "raw depth three": [g for g in unasked if depth(g, FULL) == 3],
        "never free at an optimum": [g for g in unasked if all(t[h][g] > 0 for h in optima)],
    }
    for name, pool in variants.items():
        distribution = Counter(cheapest(cost, hard[g] & hard[k]) for g, k in combinations(pool, 2))
        assert set(EXAMPLE) <= set(pool) and max(distribution) == best
        if name == "never free at an optimum":
            assert len(pool) == 111 and distribution[best] == (13 if task == TASKS[0] else 289)
        print(name, len(pool), "eligible questions, prices and counts", dict(sorted(distribution.items())))
    for g, k, target in [(33, 72, best), (34, 68, 6), (10, 13, 7 if task == TASKS[0] else None)]:
        if target is not None:
            assert {g, k} <= set(pool)
            assert cheapest(cost, hard[g] & hard[k]) == target
    return pareto(budgets), optima, merged, single


def margin_check():
    """Compare exact correction depths with the three-coordinate plane formula."""
    parities = [sum(((u & v).bit_count() % 2) << u for u in WORDS) for v in WORDS]
    costs = [[depth(h ^ f, FULL) for f in parities] for h in MASKS]
    nonlinear = [h for h in MASKS if h not in parities and (FULL ^ h) not in parities]
    checked = 0
    for m in range(1, 9):
        for rows in combinations_with_replacement(WORDS, m):
            def minority(v):
                w = sum((v & i).bit_count() % 2 for i in rows)
                return min(w, m - w)
            weights = [minority(i) for i in (1, 2, 4)]
            if min(weights) == 0:
                continue
            prices = [sum(c[i] for i in rows) for c in costs]
            base = sum(weights)
            ties = sum(2*w == m for w in weights)
            assert min(prices) == base and prices.count(base) == 2**ties
            eta = 2*m - base + min(minority(i) for i in (3, 5, 6))
            assert min(m, min(prices[h] for h in nonlinear) - base) == min(m, eta)
            checked += 1
    assert checked == 10369
    print("Exact margin comparisons", checked)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the verification checks are enabled.")
    # Once h is known the reader chooses its entire tree independently for each class.
    t = [[max(depth(f, h), depth(f, FULL ^ h)) for f in MASKS] for h in MASKS]
    for h in MASKS:
        for g in MASKS:
            assert (t[h][g] <= 1) == (reads_in_one(g, h) and reads_in_one(g, FULL ^ h))
    candidates = [g for g in MASKS if min(g.bit_count(), 8 - g.bit_count()) == 3]
    assert len(candidates) == 56
    assert all(depth(g, FULL) == 3 for g in candidates)
    assert all(f.bit_count() == 4 and depth(f, FULL) == 3 for task in TASKS for f in task)
    margin_check()
    left, right = [solve(task, t, candidates) for task in TASKS]
    assert left == right
    print("Matched Pareto budgets, exact optima, 28 forced-pair prices and 128 single floors.")


if __name__ == "__main__":
    main()
