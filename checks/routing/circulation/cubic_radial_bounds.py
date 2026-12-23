"""Exact arithmetic for the cubic estimates. Run with the section's .tex file."""

from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
import re
import sys


def check(condition, claim):
    if not condition:
        raise ArithmeticError(claim)


def logarithm(x):
    """Lower and upper bounds via the odd series in (x-1)/(x+1)."""
    check(x > 0, "log domain")
    z = (x - 1) / (x + 1)
    p = 2 * sum(z**i / i for i in range(1, 40, 2))
    tail = 2 * abs(z)**41 / (41 * (1 - z*z))
    return p - tail, p + tail


def decay(x):
    """Bounds on exp(-x) from consecutive alternating sums."""
    check(0 < x < 1, "exponential domain")
    p = sum((-x)**i / factorial(i) for i in range(17))
    return p - x**17 / factorial(17), p


def radial_parameters():
    lo, hi = F(".42108873935"), F(".42108873936")
    for a, i in ((lo, 0), (hi, 1)):
        c = 1 + 2/a
        residual = (c + 2) * decay(4/c)[i] + logarithm(a)[i] - 3
        check(residual > 0 if i == 0 else residual < 0, "radial root")
    c0, c1 = 1 + 2/hi, 1 + 2/lo
    l0, l1 = 4/c1, 4/c0
    b0, b1 = decay(l1)[0], decay(l0)[1]
    check(F(".498") < b0 < b1 < F(".499"), "b")
    check(F("5.749") < c0 < c1 < F("5.751"), "Lambda")
    check((c1 - 1 - 1/b1) * logarithm(b1/lo)[1] < F(".6"), "mixed region")
    check(2/b0 - c0 < F("-1.7"), "decreasing coefficient")
    check(c0 - 3 * F("1.000007") * F("1.91597") > F(".0015"), "test margin")
    return lo, hi, c0, c1, l0, l1, b0, b1


def lower_bound():
    a, b = F("1.68"), F(".46")

    def u(t):
        return t * (a + b*t)

    def slope(t):
        return a + 2*b*t

    for c in (F("5.730"), F("5.731")):
        # v(t) = c*t-u(t) is increasing throughout the bracket.
        left, right = F(".525"), F(".526")
        check(c*left-u(left) < 2 < c*right-u(right), "R bracket")
        for _ in range(20):
            mid = (left + right) / 2
            if c*mid - u(mid) < 2:
                left = mid
            else:
                right = mid
        A0, A1 = logarithm((c-1)/2)
        check(F(".860") < A0 < A1 < F(".862"), "A bracket")
        # e^(-A) = 2/(c-1), and the first summand decreases in R.
        def residual(t, A, i):
            return ((c - slope(t) - 2*b) * decay(t)[i]
                    + (slope(A) + 2*b) * 2/(c-1) - 3)
        if c == F("5.730"):
            check(residual(left, A1, 1) < 0, "lower root, left sign")
        else:
            check(residual(right, A0, 0) > 0, "lower root, right sign")
    for j in range(10):
        t = F(j, 10)
        low, high = logarithm(slope(t))
        q = high - t
        check(0 < low - t < q < F(".519"), "Q")
        check(u(t) + F("5.731")*q - u(q) < F("1.986"), "coefficient range")


def table(source, name):
    pattern = r"^ *" + name + r"\s*&([&0-9 \-]+)"
    row, = re.findall(pattern, source, flags=re.MULTILINE)
    values = tuple(F(int(s), 10**6) for s in row.split("&"))
    check(len(values) == 9, "coefficient count")
    return values + values[-2::-1]


def add(*terms):
    return tuple(sum(a*p[i] for a, p in terms) for i in range(17))


def constraints(K, M, omega):
    # Derivative with respect to s, elevated back to degree 16.
    def prime(p):
        diff = [0] + [p[i+1]-p[i] for i in range(16)] + [0]
        return tuple(omega * (i*diff[i] + (16-i)*diff[i+1]) for i in range(17))

    P = add((1, M), (F(1, 2), prime(K)))
    gap = add((1, K), (-1, P[::-1]))
    check(min(gap) >= 0, "nonnegative strip gap")
    B = add((1, K), (F(3, 97), gap))
    D = add((F(-100, 97), gap))
    result = [add((-1, P), (sign, prime(P))) for sign in (-1, 1)]
    for j, r, p in [(0, 0, 0), (0, F(47, 3), 0), (1, F(50, 3), 0),
                    (1, F(50, 3), F(3, 100))]:
        H = add((1, B), (j, D))
        G = add((1, H), (1, prime(B)), (p, prime(D)))
        result.extend((
            add((-1, H), (1, prime(H))),
            add((-1, H), (-1, prime(H)), (-r, D)),
            add((-1, G), (1, prime(G))),
            add((-1, G), (F(-1, 2), prime(G)), (-F(r)/2, D), (F(p-j)/2, prime(D)))
        ))
    return result


def restriction(k, i):
    """Bernstein restriction to the k-th eighth, coefficient i, times 8^16."""
    weights = [1]
    for j in [k]*(16-i) + [k+1]*i:
        weights = [(8-j)*a + j*b for a, b in zip(weights+[0], [0]+weights)]
    return weights


def upper_bound(source):
    K, M = table(source, "K"), table(source, "M")
    check(K[:3] == (0, 0, 0) and M[:2] == (0, 0), "endpoint traces")
    a0, a1, c0, c1, l0, l1, b0, b1 = radial_parameters()
    # Each coefficient has degree at most three in omega=1/L.
    values = [constraints(K, M, (c0+(c1-c0)*i/3)/4) for i in range(4)]
    restrict = [restriction(k, i) for k in range(8) for i in range(17)]
    largest = 0
    for v0, v1, v2, v3 in zip(*values, strict=True):
        # Recover the four cubic Bernstein coefficients from the four values.
        b = add((-5, v0), (18, v1), (-9, v2), (2, v3))
        c = add((2, v0), (-9, v1), (18, v2), (-5, v3))
        for poly, scale in ((v0, 1), (b, 6), (c, 6), (v3, 1)):
            for row in restrict:
                z = sum(x*y for x, y in zip(row, poly, strict=True)) / (8**16*scale)
                largest = max(largest, z)
    check(largest < F(".981"), "strict signs")
    k, m = sum(K)/17, sum(M)/17
    beta = k + 3*(k-m)/97
    check(k > 0 and m > -1 and beta > 0, "signs of integral coefficients")

    def mass_factor(length):
        return 1 + (1+k/2)*length + (1+m)*length**2/2

    low = a0*b0*mass_factor(l0) - a1*a1/2
    high = a1*b1*mass_factor(l1) - a0*a0/2
    check(F(".317") < low <= high < F(".319"), "flux")
    gain = a0 * (2*b0*k - l1*beta)
    check(gain > F(".000543"), "gain")
    check(c1 - F(".000543")/F(".319") < 3*F("1.91597"), "cost")


if __name__ == "__main__":
    lower_bound()
    upper_bound(Path(sys.argv[1]).read_text(encoding="utf-8"))
    print("Cubic bounds: both root brackets, 18 sign inequalities, flux and test margin passed.")
