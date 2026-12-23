"""Check the diagonal-weight table and the harmonic moments over the rationals."""

from collections import defaultdict
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import re
import sys


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


class Series:
    """Polynomials in x,y,z with t of order at most three, before x+y+z=1."""

    def __init__(self, terms):
        self.terms = {k: Q(c) for k, c in terms.items() if c}

    def __add__(self, other):
        out = defaultdict(Q, self.terms)
        for key, c in as_series(other).terms.items():
            out[key] += c
        return Series(out)

    __radd__ = __add__

    def __sub__(self, other):
        return self + other*(-1)

    def __mul__(self, other):
        out = defaultdict(Q)
        right = as_series(other).terms.items()
        for (r, x, y, z), a in self.terms.items():
            for (s, i, j, k), b in right:
                if r+s <= 3:
                    out[r+s, x+i, y+j, z+k] += a*b
        return Series(out)

    __rmul__ = __mul__

    def __pow__(self, order):
        return prod([self]*order, start=one)

    def binomial(self, exponent):
        h = self - 1
        require(all(key[0] for key in h.terms), "constant term")
        result = one
        for i in (3, 2, 1):
            result = 1 + h*result*((exponent+1-i)/i)
        return result

    def partial(self, i):
        out = {}
        for key, c in self.terms.items():
            if degree := key[1+i]:
                powers = list(key)
                powers[1+i] -= 1
                out[tuple(powers)] = degree*c
        return Series(out)

    def check_plane(self, orders, constant=False):
        """Vanishing (or constancy) on x+y+z=1 by homogenization."""
        for r in orders:
            block = {(0, i, j, k): c for (s, i, j, k), c in self.terms.items() if s == r}
            if not block:
                continue
            if constant:
                block[0, 0, 0, 0] = block.get((0, 0, 0, 0), 0) - sum(
                    c for (_, i, j, _), c in block.items() if i == j == 0)
            # Raise terms of smaller degree by factors of x+y+z.
            value = Series({})
            for degree in range(max(map(sum, block)) + 1):
                group = {k: c for k, c in block.items() if sum(k) == degree}
                value = value*(x+y+z) + Series(group)
            require(not value.terms, f"polynomial identity at order {r}")


def as_series(value):
    return value if isinstance(value, Series) else Series({(0, 0, 0, 0): value})


one = as_series(1)
indices = range(3)
t, x, y, z = [Series({tuple(int(i == j) for i in range(4)): 1}) for j in range(4)]
coords = x, y, z
e = x*y + y*z + z*x
p = x*y*z
V = (x-y)*(x-z)*(y-z)


def moment(series):
    def odd(r):
        return prod(range(1, 2*r, 2))

    result = Q()
    for (r, i, j, k), c in series.terms.items():
        require(r == 0, "unexpected t in moment")
        result += c*odd(i)*odd(j)*odd(k)/odd(i+j+k+1)
    return result


def read_rows(source):
    pattern = r"^ *(h_\{\d\d\}|k_\d) *&([0-9& \-]+)"
    rows = {}
    for key, data in re.findall(pattern, source, re.MULTILINE):
        q, a, b, c, d = map(int, data.split("&"))
        require(q > 0 and key not in rows, "denominator or duplicate row")
        rows[key] = (a + b*e + c*p + d*e**2)*Q(1, q)
    require(len(rows) == 6, "table length")
    return rows


def D(i, h):
    return h.partial(i) - sum(coords[j]*h.partial(j) for j in indices)


def verify(m, rows):
    order = 4-m
    h = one
    for i in range(1, order):
        row = rows[f"h_{{{m}{i}}}"]
        require(moment(row) == 0, "radial normalization")
        h = h + row*t**i
    g = [D(i, h) for i in indices]
    n = [(one - 3*r)*h + 2*r*g[i] for i, r in enumerate(coords)]
    length = h**2 + Q(2, 3)*sum(r*u**2 for r, u in zip(coords, g, strict=True))
    ratio = Q(1, 6)*sum(a**2 for a in n)*length.binomial(Q(-1))
    w = length.binomial(Q(-1, 2))*(1 + t*ratio**m).binomial(Q(1, 2*m)-1)
    v = t*w*ratio**(m-1)
    a = [D(i, v*n[i]) for i in indices]
    radial = 6*w*h
    for i, r in enumerate(coords):
        b = w*g[i]
        radial = radial - 2*((one-r)*b + r*(2*D(i, b)+a[i]))
    radial.check_plane(range(order), constant=True)

    # Exterior derivative of -w dh - sum a_i dx_i pulled back to the plane.
    form = [(-1)*w*h.partial(i)-a[i] for i in indices]
    curl = sum(form[(i+1) % 3].partial(i)-form[i].partial((i+1) % 3)
               for i in indices)
    target = V*rows[f"k_{m}"]*t**order
    (curl-target).check_plane(range(order+1))


def main(path):
    source = Path(path).read_text(encoding="utf-8")
    rows = read_rows(source)
    # The ambient Laplacian of theta_1 theta_2 theta_3 times a polynomial
    # in the squared coordinates has the same odd factor.
    for harmonic in (V, V*(e-Q(5, 23)*(x+y+z)**2)):
        laplacian = sum(6*harmonic.partial(i) + 4*r*harmonic.partial(i).partial(i)
                        for i, r in enumerate(coords))
        require(not laplacian.terms, "ambient harmonicity")
    square = p*V**2
    mass = moment(square)
    require(mass == Q(32, 4849845), "ninth harmonic moment")
    require(moment(square*e)/mass == Q(5, 23), "weighted moment")
    centered = e-Q(5, 23)
    require(moment(square*centered**2)/mass == Q(16, 7935), "degree-thirteen moment")
    data = re.findall(r"^ *(-?\d+(?:/\d+)?) *& *(\d+(?:/\d+)?) *\\*$",
                      source, re.MULTILINE)
    require(len(data) == 3, "harmonic coefficients")
    for m, (b, c) in enumerate(data, 1):
        b, c = Q(b), Q(c)
        require(b*(-1)**m > 0, "projection sign")
        (rows[f"k_{m}"] - (b+c*centered)).check_plane([0])
        verify(m, rows)
        require(moment(square*rows[f"k_{m}"]) == b*mass, "nonzero projection")
    print("Diagonal weights: normalization, radial equations, three curls and moments passed.")


if __name__ == "__main__":
    main(sys.argv[1])
