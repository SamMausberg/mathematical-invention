"""Check paired bypass costs on small odd cycles."""
from itertools import product


def bypass():
    for m in range(2, 8):
        n = 2*m+1
        d = m+1
        def price(i, j):
            if i == 0:
                return min(j, n+1-j)
            if i == j:
                return 0
            a, b = sorted((i, j))
            return min(n+1-a, n+1-b+a, b)
        matrix = [[price(i, j) for j in range(1, n+1)] for i in range(n+1)]
        for paired in product((1, 2), repeat=m):
            p = sum(paired)
            for x, v, w in product((0, 2), (0, 3), (0, p-1, p, p+1, 2*p)):
                weights = [*paired, w, *paired]
                weights[0] += x
                weights[-1] += v
                totals = [sum(a*b for a, b in zip(row, weights)) for row in matrix]
                f = d*(p+w)
                assert [totals[i] for i in (0, 1, n, d)] == [
                    f+x+v, f+p-paired[0]+2*v, f+p-paired[-1]+2*x, d*(2*p+x+v)]
                assert all(i in (0, 1, n, d) for i, z in enumerate(totals) if z == min(totals))


if __name__ == "__main__":
    bypass()
    print("Paired bypass prices verified.")
