"""Verify the finite 1024-period constants in binary-support.md."""
K = 1024
for S in range(K):
    a = [0] * K
    for j in range(K):
        n = (S - j) % K
        if not n:
            continue
        v = (n & -n).bit_length() - 1
        a[(j + v) % K] += 1
    assert sum(a) == 1023
    assert sum(x > 0 for x in a) == 674
    P = sum(x << t for t, x in enumerate(a))
    C = (-P) % ((1 << K) - 1)
    bits = bin(C)[2:].zfill(K)
    assert C.bit_count() == 398
    assert max(map(len, (bits + bits).split("0"))) == 5
print("Verified 1024 phases. Distinct levels 674, negative weight digits 398, longest cyclic run 5.")
