from pathlib import Path
"""Check the A159619 / A026491 relation: OEIS b-files vs. a from-scratch greedy."""

N = 20000
par = [bin(i).count("1") & 1 for i in range(10 * N)]

# A159619: a(1)=4; a(n) = least m > a(n-1) with ones(m) == ones(n) (mod 2)
A = [None, 4]
for n in range(2, N + 1):
    m = A[n - 1] + 1
    while par[m] != par[n]:
        m += 1
    A.append(m)

# A026491: b(0)=1; b(n) = least k > b(n-1) with ones(k-1) == ones(n-1) (mod 2)
B = [1]
for n in range(1, N + 3):
    k = B[n - 1] + 1
    while par[k - 1] != par[n - 1]:
        k += 1
    B.append(k)


def load(path):
    out = {}
    for line in open(path, encoding="utf-8"):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        i, v = line.split()[:2]
        out[int(i)] = int(v)
    return out


b159 = load(Path(__file__).with_name("b159619.txt"))   # offset 1
b264 = load(Path(__file__).with_name("b026491.txt"))   # offset 0

greedy_vs_bfile_a = [n for n in b159 if n <= N and A[n] != b159[n]]
greedy_vs_bfile_b = [n for n in b264 if n <= N + 1 and B[n] != b264[n]]

shifted_bad = [n for n in range(1, N + 1) if A[n] != B[n + 1] - 1]
printed_bad = [n for n in range(1, N + 1) if A[n] != B[n + 2] - 1]

print("greedy A vs b159619.txt mismatches :", len(greedy_vs_bfile_a), greedy_vs_bfile_a[:5])
print("greedy B vs b026491.txt mismatches :", len(greedy_vs_bfile_b), greedy_vs_bfile_b[:5])
print("n tested                           : 1 ..", N)
print("A(n) = B(n+1)-1  failures          :", len(shifted_bad), shifted_bad[:10])
print("A(n) = B(n+2)-1  failures          :", len(printed_bad), printed_bad[:10])
print("first printed-form failures (n, A(n), B(n+2)-1):",
      [(n, A[n], B[n + 2] - 1) for n in printed_bad[:6]])
print("A[1..12] =", A[1:13])
print("B[2..13] =", B[2:14])
print("B[n+1]-1 =", [B[n + 1] - 1 for n in range(1, 13)])
