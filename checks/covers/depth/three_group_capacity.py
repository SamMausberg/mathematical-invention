"""Independent checks of the exact-capacity constructions."""
from itertools import combinations, product
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "copying"))
from cover_transitions import legal, records

letters = tuple(product(range(3), range(2), range(2), range(2)))
words = [w for k in range(5) for w in combinations(letters, k) if legal(w)]


def choices(w, code):
    if code == "leaf":
        return {w}
    answer = records(w, "answer")
    if len(w) == 1:
        group, role, flag, bit = w[0]
        if code == "full" or (code == "short" and group != 2):
            return {(((group, role),), flag, bit)}
    if len(w) == 2 and w[0][0] == w[1][0]:
        group, _, flag, bit = w[0]
        if code == "answer" or (code == "long" and group == 2):
            return answer
        exact = records(w, "first")
        if code in (0, 1) and not flag:
            # Retaining the true inactive bit remains legal on promotion.
            return exact | {(next(iter(exact))[0], code)}
        return exact
    return answer


def check(a, i, b, j, target):
    cells = {}
    for x in words:
        if len(x) > i:
            continue
        for y in words:
            if len(y) > j or not legal(x+y):
                continue
            for key in product(choices(x, a), choices(y, b)):
                output = choices(x+y, target)
                cells.setdefault(key, output.copy()).intersection_update(output)
                assert cells[key], (key, x, y, target)
    print(a, i, "+", b, j, "to", target, "reached", len(cells))


for mode, k, width in (("full", 2, 55), ("full", 3, 79), ("short", 3, 77),
                       ("long", 4, 78), (0, 4, 79), (1, 4, 79)):
    alphabet = set.union(*(choices(w, mode) for w in words if len(w) <= k))
    assert len(alphabet) == width, (mode, k, len(alphabet))
check("leaf", 1, "leaf", 1, "full")
for target in ("full", "short"):
    check("full", 2, "leaf", 1, target)
for target in ("answer", "long", "first", 0, 1):
    check("full", 2, "full", 2, target)
check("answer", 4, "full", 2, "answer")
check("long", 4, "short", 3, "long")
check("first", 4, "full", 3, "first")
for flag in (0, 1):
    check(flag, 4, "first", 4, flag)
check(0, 4, 1, 4, "answer")
