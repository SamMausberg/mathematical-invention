"""One-probe covers and forced record classes for three voters."""
from itertools import product

words = list(product(range(1, 7), repeat=3))
full = (1 << len(words)) - 1


def mask(predicate):
    return sum(1 << j for j, word in enumerate(words) if predicate(word))


places = range(3)
letters = range(1, 7)
cells = [[mask(lambda x: x[i] == a) for a in letters] for i in places]
answers = [mask(lambda x: sum(bool(v & bit) for v in x) > 1) for bit in (1, 2, 4)]
predictions = [[sum(part for j, part in enumerate(parts) if code >> j & 1)
                for code in range(64)] for parts in cells]


def possible(rows, target, spare, depth):
    if not rows & target or not rows & ~target:
        return True
    return depth > 0 and any(
        all(possible(rows & part, target, spare - {i}, depth - 1) for part in cells[i])
        for i in spare)


for location, expected in enumerate((64, 3)):
    covers = 0
    for left, right in product(predictions[0], predictions[location]):
        failed = [left ^ answers[0], right ^ answers[0]]
        if failed[0] & failed[1]:
            continue
        covers += 1
        for other in answers[1:]:
            assert not all(possible(rows, other, set(places), 2) for rows in failed)
    assert covers == expected

saved = mask(lambda x: bool(x[0] & 1) ^ bool(x[1] & 2) ^ bool(x[2] & 4))
for target in answers:
    assert all(possible(rows, target, set(places), 2) for rows in (saved, full ^ saved))
    assert not all(possible(rows, target, set(places), 1) for rows in (saved, full ^ saved))
print("Three voters. Both types of covers excluded and the three-way tie verified.")
