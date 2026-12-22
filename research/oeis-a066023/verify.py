"""A066023 two-label exclusion, unbounded part. Run normally, without -O.

Each integer polynomial belongs to (F, R)^20 by exact repeated division.
All lattice computations produce only proposed changes of basis. The actual
identity and the determinant of each change are checked over the integers.
"""

import collections
import sys
from functools import lru_cache
from concurrent.futures import ProcessPoolExecutor

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

from flint import fmpz_poly as P, fmpz_mat as Mat
from itertools import combinations
from math import comb

x = P([0, 1])
F = sum((-x) ** i for i in range(7))


def mulr(a, r):
    return [
        (a[i - 1] if i else P([])) - (r * a[i] if i < len(a) else P([]))
        for i in range(len(a) + 1)
    ]


def base(i, j, k):
    R = [P([1])]
    fs = [F**l for l in range(k + 1)]
    B = []
    for l in range(k + 1):
        B.append([p * fs[k - l] for p in R])
        if l < k:
            B.append([P([])] + B[-1])
        R = mulr(mulr(R, -((-x) ** i)), -((-x) ** j))
    cols = []
    for l in range(k + 1):
        for w in (0, 1):
            a = [p * x**w for p in B[2 * l]] + [P([]) for _ in range(2 * k - 2 * l)]
            for b in reversed(B[: 2 * l]):
                q = a[len(b) - 1] // b[-1]
                if q:
                    for t, p in enumerate(b):
                        a[t] -= q * p
            cols.append(a)
    rows = []
    for a in cols:
        r = [int(a[2 * l + 1][6 * (k - l) - c]) for l in range(k) for c in [1]]
        r += [
            sum(int(a[l](-1)) * (-1) ** (l // 7) for l in range(z, 2 * k + 1, 7))
            for z in range(7)
        ]
        rows.append(r)
    M = Mat(rows)
    H, T = M.hnf(transform=True)
    ker = T.tolist()[H.rank() :]
    return [[sum(p * c for p, c in zip(v, w)) for v in zip(*cols)] for w in ker]


def certificate(i, j, k, a):
    # Check the weighted bound and specialization independently of construction.
    assert all(p.degree() + 3 * l <= 6 * k + 1 for l, p in enumerate(a) if p)
    assert P([p(-1) for p in a]) % P([1] + [0] * 6 + [1]) == 0
    # Divide by the monic quadratic in y. Each remainder at stage l
    # must be a multiple of F^(k-l).
    r = (-x) ** i + (-x) ** j
    u = (-x) ** (i + j)
    a = list(a)
    for l in range(k):
        q = [P([]) for _ in a[2:]]
        for h in range(len(a) - 1, 1, -1):
            q[h - 2] = a[h]
            a[h - 1] -= r * a[h]
            a[h - 2] -= u * a[h]
        assert a[0] % (F ** (k - l)) == 0 and a[1] % (F ** (k - l)) == 0
        a = q


def lll(M, delta=0.99):
    B, T = M.lll(transform=True, delta=delta)
    assert abs(T.det()) == 1 and T * M == B
    return B, T


def matrix(i, j, k, depth=4):

    A = base(i, j, k)
    assert len(A) == 15
    L = 6 * k + 1

    def vec(a):
        return [
            int(p[L - 3 * l - h]) if L >= 3 * l + h else 0
            for h in range(0, depth)
            for l, p in enumerate(a)
        ]

    M = Mat([vec(a) for a in A])
    B, T = lll(M)
    return [[sum(p * c for p, c in zip(v, w)) for v in zip(*A)] for w in T.tolist()]


def prepare(i, j, k):
    A = matrix(i, j, k, 3)
    d = 2 * k
    L = 6 * k + 1
    # polynomial P(n,m)(n+1)^(k-1)/n^(7k)
    M = []
    for a in A:
        certificate(i, j, k, a)
        b = [p * (x + 1) ** (k - 1) for p in a]
        M.append(
            [
                int(p[7 * k - 3 * l - h]) if 7 * k >= 3 * l + h else 0
                for h in range(7 * k + 1)
                for l, p in enumerate(b)
            ]
        )
    return Mat(M)


def transition(L, side):
    # T_i((u+side)/2) in T_j(u), scaled by 4^L
    rows = []
    for i in range(L + 1):
        if i == 0:
            a = [4**L] + [0] * L
        elif i == 1:
            a = [side * 4**L // 2, 4**L // 2] + [0] * (L - 1)
        else:
            a = [side * z - t for z, t in zip(rows[-1], rows[-2])]
            for j, t in enumerate(rows[-1][:i]):
                a[abs(j - 1)] += t // 2
                a[j + 1] += t // 2
        rows.append(a)
    return rows


def shift(maxes, side):
    D = max(maxes)
    rows = []
    for w in maxes:
        for r in transition(w, side):
            rows.append([4 ** (D - w) * v for v in r])
    R = []
    off = 0
    for w in maxes:
        for r in rows[off : off + w + 1]:
            R.append([0] * off + r + [0] * (len(rows) - off - len(r)))
        off += w + 1
    return Mat(R)


def cheb_vander(d, c, s):
    rows = []
    a = [1] + [0] * d
    for j in range(d + 1):
        rows.append([w * (2 * s) ** (d - j) for w in a])
        b = [0] * (d + 1)
        for i, t in enumerate(a[: j + 1]):
            b[i] += 2 * c * t
            b[abs(i - 1)] += t
            if i + 1 <= d:
                b[i + 1] += t
        a = b
    return Mat(rows)


def initial(W, k, N):
    d = 2 * k
    H = 16
    # exact W(t,z) to V(v,z), v=2Nt-1. discard t orders > H explicitly
    U = Mat([r[: (d + 1) * (H + 1)] for r in W.tolist()])
    rows = Mat(U.nrows() * (H + 1), d + 1, U.entries()).tolist()
    B = Mat([sum(rows[j :: H + 1], []) for j in range(H + 1)])
    B = cheb_vander(H, 1, 2 * N).transpose() * B
    V = Mat(
        [
            r
            for j in range(U.nrows())
            for r in [sum([v[j * (d + 1) : (j + 1) * (d + 1)] for v in B.tolist()], [])]
        ]
    )
    tail = max(sum(abs(int(t)) for t in r[(d + 1) * (H + 1) :]) for r in W.tolist())
    assert tail * 2**208 < N ** (H + 1)
    return Mat(U.nrows() * (H + 1), d + 1, V.entries()), (4 * N) ** H


def first(V, k, N, den, s, b):
    H = 16
    d = 2 * k
    dim = V.nrows() // (H + 1)
    M = V * cheb_vander(d, 2 * s + 1, 2 * b)
    S = 1 << 228
    den *= (4 * b) ** d
    # keep every column at least 2^-181 in norm
    A = Mat(dim, (H + 1) * (d + 1), M.entries()).tolist()
    mm = [max(abs(int(c)) for c in col) for col in zip(*A)]
    ws = [
        max(
            (
                r
                for r, v in enumerate(mm[j * (d + 1) : (j + 1) * (d + 1)])
                if v * 2**181 >= den
            ),
            default=-1,
        )
        for j in range(H + 1)
    ]
    while ws[-1] == -1:
        ws.pop()
    idx = [j * (d + 1) + r for j, w in enumerate(ws) for r in range(w + 1)]
    M = Mat([[int(row[i]) * S // den for i in idx] for row in A])
    B, T = lll(M)
    # sup norm error per original row <= 2^-170. transform
    a = max(sum(map(abs, r)) for r in T.tolist())
    assert a < 2**123
    # shrink by discarding tiny columns after first reduction
    B = B.tolist()
    keep = []
    new = []
    for w in ws:
        off = sum(t + 1 for t in ws[: len(new)])
        h = max(
            (r for r in range(w + 1) if any(abs(v[off + r]) * 2**84 > S for v in B)),
            default=-1,
        )
        new.append(h)
        keep.extend(range(off, off + h + 1))
    while new[-1] < 0:
        new.pop()
    M = Mat([[r[z] // (1 << 118) for z in keep] for r in B])
    # 2^-74 upper bounds discarded part and rounding per reduced row, plus a*2^-170
    err = (1 << 36) + ((int(a) + (1 << 60) - 1) >> 60)
    return M, 1 << 110, err, new, T


@lru_cache(None)
def halves(ws):
    return shift(ws, -1), shift(ws, 1)


def walk(M, S, err, ws, lo, lev, maxlev, hist, acc, prev=None):
    # recursively prove numerator strictly less in absolute value than 1 for a spanning set
    B, T = lll(M, delta=0.9)
    # FLINT returns a unimodular transformation.
    T = T if prev == None else T * prev
    t = max(sum(map(abs, row)) for row in T.tolist())
    e = err * t
    rows = B.tolist()
    ok = all(sum(map(abs, r)) + e < S for r in rows)
    if ok:
        hist[lev] += 1
        return
    if lev >= maxlev or e * 10 > S:
        acc.append((lo, lev))
        return
    D = 4 ** max(ws)
    for i, H in enumerate(halves(tuple(ws))):
        # Each child is an exact Chebyshev restriction of the parent approximation.
        walk(B * H, S * D, err * D, ws, 2 * lo + i, lev + 1, maxlev, hist, acc, T)


def endpoint(W, k, side, i, j, N=1680000, L=19):
    d = 2 * k
    D = 7 * k
    b = 1 << L
    # Rows are coefficients of t^h u^r, u=z or 1-z
    R = Mat(
        [
            [
                (1 if side == 0 else (-1) ** r) * comb(a, r) * (side ** (a - r))
                if a >= r
                else 0
                for r in range(d + 1)
            ]
            for a in range(d + 1)
        ]
    )
    C = Mat(W.nrows() * (D + 1), d + 1, W.entries()) * R
    Y = Mat(W.nrows(), W.ncols(), C.entries()).tolist()
    den = [
        comb(k, h // 7) if h % 7 == 0 and r == 0 else 0
        for h in range(D + 1)
        for r in range(d + 1)
    ]
    assert Y[0] == den or Y[0] == [-v for v in den]
    Y = Mat([[a - row[0] * v for a, v in zip(row, den)] for row in Y[1:]])
    # small rows force every difference to vanish, check after the exact transformation.
    cols = [(h * (d + 1) + r, N**h * b**r) for h in range(D + 1) for r in range(d + 1)]
    # A Chebyshev representation on the one-sided box improves the bound.
    V, den = initial(Y, k, N)
    V = V * cheb_vander(d, 1, 2 * b)
    den *= (4 * b) ** d
    C = Mat(Y.nrows(), 17 * (d + 1), V.entries())
    idx = [
        a for a, col in enumerate(zip(*C.tolist())) if max(map(abs, col)) * 2**175 > den
    ]
    A = Mat([[row[c] * 2**210 // den for c in idx] for row in C.tolist()])
    _, T = lll(A)
    assert T.det() != 0
    mx = max(sum(map(abs, row)) for row in (T * C).tolist())
    assert (
        mx * 2**208 + den * max(sum(map(abs, row)) for row in T.tolist()) < den * 2**208
    )

    # Prove a directional derivative has a fixed sign or that two independent gradients remain independent.
    def err(row):
        return sum(
            ((h + r) * abs(int(v)) * (1 << 100) + b ** (h + r - 1) - 1)
            // b ** (h + r - 1)
            for v, (idx, m) in zip(row, cols)
            if v
            for h, r in [divmod(idx, d + 1)]
            if h + r > 1
        )

    a = [(int(row[1]), int(row[d + 1]), err(row)) for row in Y.tolist()]
    if (i < 3 and not side) or (i == 3 and side):
        # z=-(-n)^i/n^3.  Exact vanishing by substitution.
        for row in Y.tolist():
            rem = P([])
            for h in reversed(range(D + 1)):
                rem = rem * x + P(row[h * (d + 1) : (h + 1) * (d + 1)])(
                    (-1) ** (i + 1) * x ** (3 - i) if not side else P([])
                )
            assert not rem
        assert any(abs(c) * (1 << 100) > e for c, v, e in a)
    else:
        assert any(
            abs(c * w - v * l) * (1 << 100) ** 2
            > ((abs(c) + abs(v)) * f + (abs(w) + abs(l)) * e) * (1 << 100) + 2 * e * f
            for c, v, e in a
            for l, w, f in a
        )


def verify(pair):
    i, j = pair
    k = 20
    N = 1680000
    W = prepare(i, j, k)
    for side in range(2):
        endpoint(W, k, side, i, j)
    V, den = initial(W, k, N)
    hist = collections.Counter()
    acc = []
    for s in range(1024):
        M, S, e, ws, T = first(V, k, N, den, s, 1024)
        walk(M, S, e, ws, s, 10, 19, hist, acc)
    assert set(acc).issubset({(0, 19), ((1 << 19) - 1, 19)}), (pair, acc[:10])
    assert (
        sum(count * (1 << (19 - level)) for level, count in hist.items()) + len(acc)
        == 1 << 19
    )
    print(
        "Verified",
        i,
        j,
        "interior cells",
        sum(hist.values()),
        "endpoint cells",
        len(acc),
        flush=True,
    )
    return sum(hist.values()) + len(acc)


if __name__ == "__main__":
    pairs = [(1, 5), (2, 5), (0, 5), (4, 5), (5, 6)]
    pairs.extend(p for p in combinations(range(7), 2) if p[1] >= 4 and p not in pairs)
    assert len(pairs) == len(set(pairs)) == 15
    with ProcessPoolExecutor(
        max_workers=int(sys.argv[1]) if len(sys.argv) > 1 else 4
    ) as ex:
        print("All high pairs verified. Total cells", sum(ex.map(verify, pairs)))
