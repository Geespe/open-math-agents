"""Exact discriminant checks for the four triples in LowTriples.md.

Run with Python 3 and SymPy.  No numerical root finding is used.
"""

from itertools import combinations

import sympy as sp


def check(indices):
    x, y, c = sp.symbols("x y c")
    f = sum((-x)**i for i in range(7))
    shifts = (0, 1, 1-x, x*x-x+1)
    p = sp.prod(y-shifts[i] for i in indices) - c*f
    d = sp.discriminant(p, y)
    assert sp.degree(d, x) == 12
    lc = -c*(27*c+4) if 3 in indices else -27*c**2
    assert sp.expand(sp.LC(d, x) - lc) == 0

    # A primitive polynomial with leading coefficient a unit mod 11 and
    # no zero in F_11 has no rational zero, by the rational root theorem.
    r = sp.Poly(sp.resultant(d, sp.diff(d, x), x), c, domain=sp.ZZ)
    exponent = {(0, 1, 2): 16, (0, 1, 3): 8,
                (0, 2, 3): 8, (1, 2, 3): 15}[indices]
    removed = c**exponent * (27*c+4 if 3 in indices else 1)
    reduced = r.exquo(sp.Poly(removed, c, domain=sp.ZZ)).primitive()[1]
    assert reduced.LC() % 11 != 0
    values = [int(reduced.eval(t) % 11) for t in range(11)]
    assert 0 not in values
    print(indices, "degree", reduced.degree(), "residues", values)

    # At the only possible nonzero rational exceptional parameter the
    # degree drops by one. Compute the new gcd directly over the rationals.
    if 3 in indices:
        special = sp.Poly(d.subs(c, sp.Rational(-4, 27)), x, domain=sp.QQ)
        assert special.degree() == 11 and special.gcd(special.diff()).degree() == 0
        print("  c = -4/27 has squarefree discriminant of degree 11")


if __name__ == "__main__":
    for triple in combinations(range(4), 3):
        check(triple)

