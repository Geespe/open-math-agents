// Benchmark: measure witness-scan cost for sampled n
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef unsigned long long u64;
typedef unsigned int u32;

int main(int argc, char** argv) {
    u64 N = argc > 1 ? strtoull(argv[1], 0, 10) : 20000000ULL; // sieve primes up to N (target 2n <= 2N)
    u64 lo = argc > 2 ? strtoull(argv[2], 0, 10) : 1ULL;
    u64 hi = argc > 3 ? strtoull(argv[3], 0, 10) : min(N, lo + 200000 - 1);
    if (hi > N) hi = N;
    u64 half = N + 1;
    vector<uint8_t> is(half, 1);
    is[0] = 0;
    for (u64 i = 1;; i++) {
        u64 p = 2 * i + 1;
        if (p * p > 2 * N + 1) break;
        if (is[i]) for (u64 j = (p * p) >> 1; j < half; j += p) is[j] = 0;
    }
    vector<u32> primes;
    primes.reserve((size_t)(N / log((double)max<double>(N, 10)) * 1.2) + 100);
    for (u64 i = 1; i < half; i++) {
        u64 p = 2 * i + 1;
        if (p > N) break;
        if (is[i]) primes.push_back((u32)p);
    }
    fprintf(stderr, "primes up to %llu: %zu\n", N, primes.size());
    u64 cntsum = 0, cntmax = 0, n_over_1000 = 0, nowit = 0;
    u64 endpsum = 0, endpmax = 0;
    vector<u64> hist(24, 0);
    double t0 = omp_get_wtime();
    for (u64 n = lo; n <= hi; n++) {
        u32 target = (u32)(2 * n);
        int prev = -1;
        u64 cnt = 0;
        for (u32 p : primes) {
            if (p > n) break;
            cnt++;
            if (is[(target - p) >> 1]) {
                if (prev >= 0 && p - (u32)prev <= 6) break;
                prev = (int)p;
            }
        }
        cntsum += cnt;
        if (cnt > cntmax) { cntmax = cnt; endpmax = 0; }
        if (cnt > 1000) n_over_1000++;
        // log2 histogram
        u64 b = 0, c = cnt; while (c >>= 1) b++;
        hist[b]++;
        if (cnt == 0) nowit++;
    }
    double t1 = omp_get_wtime();
    u64 num = hi - lo + 1;
    printf("N=%llu range=[%llu,%llu] count=%llu time=%.3fs per_n=%.1fns\n", N, lo, hi, num, t1 - t0, (t1 - t0) * 1e9 / num);
    printf("avg_scan=%.1f max_scan=%llu frac>1000=%.4f n_scan0=%llu\n", (double)cntsum / num, cntmax, (double)n_over_1000 / num, nowit);
    for (int i = 0; i < 24; i++) if (hist[i]) printf("hist 2^%d..2^%d: %llu\n", i, i + 1, hist[i]);
    return 0;
}
