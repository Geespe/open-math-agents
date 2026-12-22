// Independent cross-check: classic full sieving (different implementation),
// Miller-Rabin validation of the sieve, and recomputation of sampled
// first-witness gaps using the classic sieve.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef uint64_t u64;
typedef uint32_t u32;
typedef unsigned __int128 u128;

static u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
static u64 powmod(u64 a, u64 e, u64 m) {
    u64 r = 1 % m; a %= m;
    while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; }
    return r;
}
static bool isPrimeMR(u64 n) {
    if (n < 2) return false;
    for (u64 p : {2ULL,3ULL,5ULL,7ULL,11ULL,13ULL,17ULL,19ULL,23ULL,29ULL,31ULL,37ULL}) {
        if (n % p == 0) return n == p;
    }
    u64 d = n - 1; int s = 0;
    while (!(d & 1)) { d >>= 1; s++; }
    for (u64 a : {2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL}) {
        if (a % n == 0) continue;
        u64 x = powmod(a % n, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int r = 1; r < s; r++) {
            x = mulmod(x, x, n);
            if (x == n - 1) { composite = false; break; }
        }
        if (composite) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    u64 N = argc > 1 ? strtoull(argv[1], 0, 10) : 100000000ULL;
    u64 M = 2 * N;
    double t0 = omp_get_wtime();
    vector<bool> comp(M + 1, false);
    comp[0] = comp[1] = true;
    for (u64 i = 2; i * i <= M; i++)
        if (!comp[i]) for (u64 j = i * i; j <= M; j += i) comp[j] = true;
    double t1 = omp_get_wtime();
    u64 piN = 0, piM = 0;
    for (u64 i = 2; i <= N; i++) if (!comp[i]) piN++;
    for (u64 i = 2; i <= M; i++) if (!comp[i]) piM++;
    printf("classic sieve to %llu in %.3fs; pi(%llu)=%llu pi(%llu)=%llu\n",
           (unsigned long long)M, t1 - t0, (unsigned long long)N, (unsigned long long)piN,
           (unsigned long long)M, (unsigned long long)piM);

    // Miller-Rabin validation of the classic sieve
    int bad = 0;
    mt19937_64 rng(999);
    for (int i = 0; i < 30000; i++) {
        u64 x = 3 + 2 * (rng() % ((M - 3) / 2 + 1));
        if (x > M) x = M - 1;
        bool sv = !comp[x], mr = isPrimeMR(x);
        if (sv != mr) { bad++; if (bad <= 10) printf("MR MISMATCH x=%llu sieve=%d mr=%d\n", (unsigned long long)x, (int)sv, (int)mr); }
    }
    u64 exh = 0;
    for (u64 x = 3; x <= 1000001; x += 2) { exh++; if ((!comp[x]) != isPrimeMR(x)) bad++; }
    printf("Miller-Rabin vs classic sieve: 30000 random odd + %llu exhaustive odd <=1e6; mismatches=%d\n",
           (unsigned long long)exh, bad);

    // Recompute sampled first-witness gaps with the classic sieve
    if (argc > 2) {
        ifstream fin(argv[2]);
        if (!fin) { printf("cannot open sample file %s\n", argv[2]); return 1; }
        u64 n; int g;
        u64 tot = 0, ok = 0, badc = 0;
        u64 gapcnt[9] = {0};
        while (fin >> n >> g) {
            u32 tgt = (u32)(2 * n);
            int prev = -1, gap = 0;
            for (u64 p = 3; p <= n; p += 2) {
                if (!comp[p] && !comp[tgt - p]) {
                    if (prev >= 0 && p - (u64)prev <= 6) { gap = (int)(p - (u64)prev); break; }
                    prev = (int)p;
                }
            }
            tot++;
            if (gap == g) ok++;
            else { badc++; if (badc <= 20) printf("SAMPLE MISMATCH n=%llu odd-sieve-gap=%d classic-gap=%d\n", (unsigned long long)n, g, gap); }
            if (gap >= 0 && gap <= 8) gapcnt[gap]++;
        }
        printf("sample cross-check: %llu lines, agree=%llu mismatch=%llu\n",
               (unsigned long long)tot, (unsigned long long)ok, (unsigned long long)badc);
        printf("sample gap counts: 0=%llu 2=%llu 4=%llu 6=%llu\n",
               (unsigned long long)gapcnt[0], (unsigned long long)gapcnt[2],
               (unsigned long long)gapcnt[4], (unsigned long long)gapcnt[6]);
    }
    return 0;
}
