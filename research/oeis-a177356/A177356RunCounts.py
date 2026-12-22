"""Check the exact one-step loss formula against a run-length count."""
from math import exp


def test(b, n, c, levels):
    dist = [1.0]
    k, prev = 0, None
    history = [1.0]
    rate = c*(b-1)/b**2
    m = n
    while True:
        m += 1
        old = k
        while c*b**(k+1) <= (b-1)*m+b:
            k += 1
            if prev is not None and k == levels+1:
                print("b, c, k, block ratio, limit", b, c, k-1,
                      round(sum(dist)/prev, 8), round(exp(-rate), 8))
            prev = sum(dist)
            if k > levels:
                return
        dist = [sum(dist)*(b-1)/b]+[v/b for v in dist[:k]]
        if m-k-2 >= n:
            actual = history[-1]-sum(dist)
            predicted = (b-1)*history[m-k-2-n]/b**(k+2) if old == k else 0
            assert abs(actual-predicted) < 1e-13
        history.append(sum(dist))


if __name__ == "__main__":
    for base, length in ((2, 15), (3, 9), (4, 7), (5, 6), (7, 5)):
        for scale in (base, 2*base-1):
            test(base, 5, scale, length)

