"""Search for the auxiliary polynomial of CubeGap.lean.

Run with Python 3 and python-flint 0.9.0. The row is checked by monic
division without reference to the basis transformation used to find it.
Here x is n and a list of polynomials holds coefficients in increasing
powers of h. The list b is triangular, with diagonal entries powers of F.
"""

from flint import fmpz_poly as P, fmpz_mat as M
from math import comb

x = P([0, 1])
F = x**7 + 1


def mul(a, b):
    p = [P([]) for _ in range(len(a) + len(b) - 1)]
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            p[i + j] += u * v
    return p


def powers(k, p=4, q=5, r=-1, w=3, sgn=1):
    # q*xdeg + p*ydeg <= 7k*q + r
    D = 7 * k * q + r
    E = D // p
    G = [(x**w) ** (7 - a) * comb(7, a) * (-1) ** (a + 1) for a in range(8)]
    G[0] -= sgn
    G = [g % F for g in G]
    b = []
    R = [P([1])]
    for j in range(E + 1):
        if j and j % 7 == 0 and j <= 7 * k:
            R = mul(R, G)
        b.append(
            [P([])] * (j % 7 if j < 7 * k else j - 7 * k)
            + [v * F ** max(k - j // 7, 0) for v in R]
        )
    columns = []
    constraints = []
    for j in range(E + 1):
        left = max(k - j // 7, 0) * 7
        right = (D - p * j) // q
        for e in range(right + 1 - left):
            A = [z * x**e for z in b[j]] + [P([]) for _ in range(E - j)]
            for l in reversed(range(j)):
                if A[l]:
                    t = A[l] // b[l][-1]
                    if t:
                        for i, v in enumerate(b[l]):
                            A[i] -= v * t
            columns.append(A)
        constraints.extend([(j, t) for t in range(right + 1, left)])
    if not columns:
        return []

    def vec(a):
        return [a[j][t] for j, t in constraints]

    c = M([vec(a) for a in columns])
    H, T = c.hnf(transform=True)
    rows = T.tolist()[H.rank() :]
    if not rows:
        return []
    polys = [
        [sum(z * u for z, u in zip(row, col)) for col in zip(*columns)] for row in rows
    ]
    A = M(
        [
            [t[e] for j, t in enumerate(poly) for e in range((D - p * j) // q + 1)]
            for poly in polys
        ]
    )
    _, U = A.lll(transform=True)
    return [
        [sum(z * u for z, u in zip(row, col)) for col in zip(*polys)]
        for row in U.tolist()
    ]


if __name__ == "__main__":
    rows = powers(3, 4, 5)
    # Choose the row with the desired leading coefficient up to sign.
    row = next(a for a in rows if abs(a[11][12]) == 101544619141929670)
    if row[11][12] < 0:
        row = [-v for v in row]
    terms = [(e, j, int(c)) for j, u in enumerate(row) for e, c in enumerate(u) if c]
    terms.sort(key=lambda t: -5 * t[0] - 4 * t[1])
    assert len(terms) == 40
    assert all(5 * e + 4 * j < 105 for e, j, c in terms)
    G = [P([]), 7 * x**4, -21 * x, -35 * x**5, 35 * x**2, 21 * x**6, -7 * x**3, P([1])]
    for i in range(4):
        quotient = [P([]) for _ in range(max(len(row) - 7, 0))]
        for j in reversed(range(len(quotient))):
            v = quotient[j] = row[j + 7]
            for l, z in enumerate(G):
                row[j + l] -= v * z
        assert all(not (a % (F ** (3 - i))) for a in row)
        row = quotient
    assert not row
    print("n exponent, h exponent, coefficient")
    for t in terms:
        print(*t)
