// A240697 verification program
//   exact mode: compute exact a(n) for n=1..10000, compare with ../bfile.txt
//   scan  mode: for n=1..N find first witness gap <= 6 among lower endpoints
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef uint64_t u64;
typedef uint32_t u32;

static const int LISTED[] = {1,2,3,4,6,16,19,31,34,44,64,76,79,86,124,139,181,229,
                             259,269,274,314,391,404,484,499,604,619,691,709,859,1054,
                             1129,1399,1469,1559,1574,2729,4006,5804};
static const int NLISTED = 40;
static bool isListed(u32 n) {
    if (n > 5804) return false;
    for (int i = 0; i < NLISTED; i++) if ((u32)LISTED[i] == n) return true;
    return false;
}

// is[ x>>1 ] == 1 iff odd x is prime, for odd x <= X
static vector<uint8_t> sieveOdd(u64 X) {
    u64 half = X / 2 + 1;
    vector<uint8_t> is(half, 1);
    is[0] = 0; // 1 not prime
    for (u64 i = 1;; i++) {
        u64 p = 2 * i + 1;
        if (p * p > X) break;
        if (is[i]) for (u64 j = (p * p) >> 1; j < half; j += p) is[j] = 0;
    }
    return is;
}

static vector<u32> primesUpto(const vector<uint8_t>& is, u64 B) {
    vector<u32> pr;
    pr.reserve((size_t)(B / max(2.0, log((double)max<double>(B, 10.0))) * 1.15) + 100);
    for (u64 i = 1;; i++) {
        u64 p = 2 * i + 1;
        if (p > B) break;
        if (is[i]) pr.push_back((u32)p);
    }
    return pr;
}

// exact a(n): min gap between consecutive lower endpoints, 0 if <2 of them
static u64 exactA(u64 n, const vector<u32>& primes, const vector<uint8_t>& is) {
    int prev = -1;
    u64 mg = 0;
    u32 t = (u32)(2 * n);
    for (u32 p : primes) {
        if (p > n) break;
        if (is[(t - p) >> 1]) {
            if (prev >= 0) { u64 d = p - (u64)prev; if (mg == 0 || d < mg) mg = d; }
            prev = (int)p;
        }
    }
    return mg;
}

static int log2bin(u64 c) { int b = 0; while (c >>= 1) b++; return b; }

struct Worst { u64 cnt; u32 n; u32 p; };

struct TL {
    u64 g2 = 0, g4 = 0, g6 = 0, g0 = 0;
    u64 over1000p = 0, over1000o = 0, over10000p = 0, over10000o = 0;
    u64 maxcnt = 0; u32 maxcnt_n = 0, maxcnt_p = 0;
    u64 maxodd = 0; u32 maxodd_n = 0, maxodd_p = 0;
    u64 maxwitp = 0; u32 maxwitp_n = 0;
    u64 maxfinalp = 0; u32 maxfinalp_n = 0;
    u64 histP[36] = {0}, histO[36] = {0};
    vector<u32> nowit, anom;
    Worst worst[10] = {};
    int worstCnt = 0;
    void noteWorst(u64 cnt, u32 n, u32 p) {
        if (worstCnt < 10 || cnt > worst[worstCnt - 1].cnt) {
            int pos = worstCnt < 10 ? worstCnt : 9;
            worst[pos] = {cnt, n, p};
            if (worstCnt < 10) worstCnt++;
            sort(worst, worst + worstCnt, [](const Worst& a, const Worst& b) { return a.cnt > b.cnt; });
        }
    }
};

int main(int argc, char** argv) {
    string mode = argc > 1 ? argv[1] : "exact";

    if (mode == "exact") {
        const u64 NB = 10000;
        auto is = sieveOdd(2 * NB);
        auto primes = primesUpto(is, NB);
        // load b-file
        vector<int> b(NB + 1, -1);
        {
            ifstream fin("../bfile.txt");
            string line;
            int got = 0;
            while (getline(fin, line)) {
                if (line.empty()) continue;
                istringstream ss(line);
                u64 n; long long v;
                if (!(ss >> n >> v)) continue;
                if (n >= 1 && n <= NB) { b[n] = (int)v; got++; }
            }
            printf("b-file: parsed %d entries for n=1..10000\n", got);
            for (u64 n = 1; n <= NB; n++) if (b[n] < 0) printf("b-file MISSING n=%llu\n", (unsigned long long)n);
        }
        int mismatch = 0, matches = 0;
        vector<int> bad;
        for (u64 n = 1; n <= NB; n++) {
            u64 a = exactA(n, primes, is);
            if (b[n] < 0) continue;
            if ((long long)a == b[n]) matches++;
            else { mismatch++; bad.push_back((int)n); printf("MISMATCH n=%llu computed=%llu bfile=%d\n", (unsigned long long)n, (unsigned long long)a, b[n]); }
        }
        printf("exact: n=1..10000 matches=%d mismatches=%d\n", matches, mismatch);
        if (bad.size()) { printf("mismatch list:"); for (int n : bad) printf(" %d", n); printf("\n"); }
        printf("\nn a(n) for n=1..30:\n");
        for (u64 n = 1; n <= 30; n++) {
            u64 a = exactA(n, primes, is);
            printf("%llu %llu  (b=%d)%s\n", (unsigned long long)n, (unsigned long long)a, b[n], (b[n] >= 0 && (long long)a == b[n]) ? "" : "  <-- DIFF");
        }
        printf("\nknown exceptional values:\n");
        int exc[] = {16, 34, 76, 181, 229, 19};
        for (int n : exc) {
            u64 a = exactA(n, primes, is);
            printf("a(%d)=%llu (b=%d)\n", n, (unsigned long long)a, b[n]);
        }
        // set from b-file where a(n) not in {2,4,6}
        vector<int> fromB;
        for (u64 n = 1; n <= NB; n++) if (b[n] >= 0 && b[n] != 2 && b[n] != 4 && b[n] != 6) fromB.push_back((int)n);
        printf("\nb-file exceptions (a(n) not in {2,4,6}), %zu values:\n", fromB.size());
        for (int n : fromB) printf(" %d", n);
        printf("\n");
        vector<int> L(LISTED, LISTED + NLISTED);
        printf("listed set size=%d; b-file exception set == listed? %s\n", NLISTED, fromB == L ? "YES" : "NO");
        printf("exact a(n) for all 40 listed n:\n");
        for (int n : L) printf("  a(%d)=%llu\n", n, (unsigned long long)exactA(n, primes, is));
        return 0;
    }

    if (mode == "sample") {
        u64 N = strtoull(argv[2], 0, 10);
        u64 seed = strtoull(argv[3], 0, 10);
        u64 cnt = strtoull(argv[4], 0, 10);
        auto is = sieveOdd(2 * N);
        auto primes = primesUpto(is, N);
        mt19937_64 rng(seed);
        for (u64 i = 0; i < cnt; i++) {
            u64 n = 1 + rng() % N;
            u32 tgt = (u32)(2 * n);
            int prev = -1, gap = 0;
            for (u32 p : primes) {
                if (p > n) break;
                if (is[(tgt - p) >> 1]) {
                    if (prev >= 0 && p - (u32)prev <= 6) { gap = (int)(p - (u32)prev); break; }
                    prev = (int)p;
                }
            }
            printf("%llu %d\n", (unsigned long long)n, gap);
        }
        return 0;
    }

    // ---------------- scan mode ----------------
    u64 N = argc > 2 ? strtoull(argv[2], 0, 10) : 20000000ULL;
    double T0 = omp_get_wtime();
    auto is = sieveOdd(2 * N);
    auto primes = primesUpto(is, N);
    double T1 = omp_get_wtime();
    printf("scan N=%llu  sieve_primes=%zu  sieve_time=%.3fs\n", (unsigned long long)N, primes.size(), T1 - T0);
    const size_t NP = primes.size();
    const u32* pr = primes.data();

    vector<uint8_t> gapSmall(10001, 0);

    TL gl;
#pragma omp parallel
    {
        TL t;
#pragma omp for schedule(static)
        for (long long nn = 1; nn <= (long long)N; nn++) {
            u32 n = (u32)nn;
            u32 tgt = 2 * n;
            int prev = -1;
            int gap = 0;
            u64 cnt = 0;
            u32 p = 0, lastp = 0;
            for (size_t k = 0; k < NP; k++) {
                p = pr[k];
                if (p > n) break;
                cnt++; lastp = p;
                if (is[(tgt - p) >> 1]) {
                    if (prev >= 0 && p - (u32)prev <= 6) { gap = (int)(p - (u32)prev); break; }
                    prev = (int)p;
                }
            }
            u64 oddspan = lastp ? ((u64)lastp - 1) / 2 : 0;
            if (n <= 10000) gapSmall[n] = (uint8_t)gap;
            if (gap == 2) t.g2++; else if (gap == 4) t.g4++; else if (gap == 6) t.g6++;
            else { t.g0++; t.nowit.push_back(n); }
            if (gap > 0 && n <= 5804 && isListed(n)) t.anom.push_back(n);
            if (cnt > 1000) t.over1000p++;
            if (oddspan > 1000) t.over1000o++;
            if (cnt > 10000) t.over10000p++;
            if (oddspan > 10000) t.over10000o++;
            if (cnt > t.maxcnt) { t.maxcnt = cnt; t.maxcnt_n = n; t.maxcnt_p = lastp; }
            if (oddspan > t.maxodd) { t.maxodd = oddspan; t.maxodd_n = n; t.maxodd_p = lastp; }
            if (lastp > t.maxfinalp) { t.maxfinalp = lastp; t.maxfinalp_n = n; }
            if (gap > 0 && p > t.maxwitp) { t.maxwitp = p; t.maxwitp_n = n; }
            t.histP[log2bin(cnt)]++;
            t.histO[log2bin(oddspan)]++;
            t.noteWorst(cnt, n, lastp);
        }
#pragma omp critical
        {
            gl.g2 += t.g2; gl.g4 += t.g4; gl.g6 += t.g6; gl.g0 += t.g0;
            gl.over1000p += t.over1000p; gl.over1000o += t.over1000o;
            gl.over10000p += t.over10000p; gl.over10000o += t.over10000o;
            if (t.maxcnt > gl.maxcnt) { gl.maxcnt = t.maxcnt; gl.maxcnt_n = t.maxcnt_n; gl.maxcnt_p = t.maxcnt_p; }
            if (t.maxodd > gl.maxodd) { gl.maxodd = t.maxodd; gl.maxodd_n = t.maxodd_n; gl.maxodd_p = t.maxodd_p; }
            if (t.maxwitp > gl.maxwitp) { gl.maxwitp = t.maxwitp; gl.maxwitp_n = t.maxwitp_n; }
            if (t.maxfinalp > gl.maxfinalp) { gl.maxfinalp = t.maxfinalp; gl.maxfinalp_n = t.maxfinalp_n; }
            for (int i = 0; i < 36; i++) { gl.histP[i] += t.histP[i]; gl.histO[i] += t.histO[i]; }
            gl.nowit.insert(gl.nowit.end(), t.nowit.begin(), t.nowit.end());
            gl.anom.insert(gl.anom.end(), t.anom.begin(), t.anom.end());
            for (int i = 0; i < t.worstCnt; i++) gl.noteWorst(t.worst[i].cnt, t.worst[i].n, t.worst[i].p);
        }
    }
    double T2 = omp_get_wtime();
    sort(gl.nowit.begin(), gl.nowit.end());
    sort(gl.anom.begin(), gl.anom.end());

    printf("scan_time=%.3fs total=%.3fs\n", T2 - T1, T2 - T0);
    printf("gap counts: gap2=%llu gap4=%llu gap6=%llu no_witness=%llu\n",
           (unsigned long long)gl.g2, (unsigned long long)gl.g4,
           (unsigned long long)gl.g6, (unsigned long long)gl.g0);
    printf("no_witness set (%zu):", gl.nowit.size());
    for (u32 n : gl.nowit) printf(" %u", n);
    printf("\n");
    printf("listed-with-witness (must be empty) (%zu):", gl.anom.size());
    for (u32 n : gl.anom) printf(" %u", n);
    printf("\n");
    // classify no_witness against listed
    vector<u32> nowit_notlisted, listed_missing;
    for (u32 n : gl.nowit) if (!isListed(n)) nowit_notlisted.push_back(n);
    for (int i = 0; i < NLISTED; i++) {
        u32 n = (u32)LISTED[i];
        if (n <= N && !binary_search(gl.nowit.begin(), gl.nowit.end(), n)) listed_missing.push_back(n);
    }
    printf("no_witness NOT in listed (%zu):", nowit_notlisted.size());
    for (u32 n : nowit_notlisted) printf(" %u", n);
    printf("\n");
    printf("listed n<=N that DID have a witness (%zu):", listed_missing.size());
    for (u32 n : listed_missing) printf(" %u", n);
    printf("\n");
    printf("cost: n_with>1000_primes=%llu (%.4f%%)  n_with>1000_oddvalues=%llu (%.4f%%)\n",
           (unsigned long long)gl.over1000p, 100.0 * gl.over1000p / N,
           (unsigned long long)gl.over1000o, 100.0 * gl.over1000o / N);
    printf("cost: n_with>10000_primes=%llu  n_with>10000_oddvalues=%llu\n",
           (unsigned long long)gl.over10000p, (unsigned long long)gl.over10000o);
    printf("max primes examined: %llu at n=%u (last p=%u)\n",
           (unsigned long long)gl.maxcnt, gl.maxcnt_n, gl.maxcnt_p);
    printf("max odd values examined: %llu at n=%u (last p=%u)\n",
           (unsigned long long)gl.maxodd, gl.maxodd_n, gl.maxodd_p);
    printf("max p at witness discovery: %llu at n=%u\n", (unsigned long long)gl.maxwitp, gl.maxwitp_n);
    printf("max final p over all n: %llu at n=%u\n", (unsigned long long)gl.maxfinalp, gl.maxfinalp_n);
    printf("top-10 worst by primes examined (cnt, n, lastp):\n");
    for (int i = 0; i < gl.worstCnt; i++)
        printf("  %llu  n=%u  p=%u\n", (unsigned long long)gl.worst[i].cnt, gl.worst[i].n, gl.worst[i].p);
    printf("hist primes examined (log2 bins, nonzero):\n");
    for (int i = 0; i < 36; i++) if (gl.histP[i]) printf("  2^%d: %llu\n", i, (unsigned long long)gl.histP[i]);
    printf("hist odd values examined (log2 bins, nonzero):\n");
    for (int i = 0; i < 36; i++) if (gl.histO[i]) printf("  2^%d: %llu\n", i, (unsigned long long)gl.histO[i]);

    // exact a(n) for every no-witness n (cheap: all are tiny if conjecture holds)
    printf("exact verification of no_witness set:\n");
    for (u32 n : gl.nowit) {
        u64 a = exactA(n, primes, is);
        printf("  n=%u exact_a=%llu %s\n", n, (unsigned long long)a, isListed(n) ? "(listed)" : "(NOT LISTED!)");
    }

    // consistency with b-file for n<=10000
    if (N >= 10000 && !gl.nowit.empty()) {
        vector<int> b(10001, -1);
        ifstream fin("../bfile.txt");
        string line; int got = 0;
        while (getline(fin, line)) {
            if (line.empty()) continue;
            istringstream ss(line);
            u64 n; long long v;
            if (!(ss >> n >> v)) continue;
            if (n >= 1 && n <= 10000) { b[n] = (int)v; got++; }
        }
        // scan records the FIRST witness gap <=6 (which may exceed the true minimum gap).
        // Valid checks: witness exists iff a(n) in {2,4,6}; and gap_scanned >= a(n).
        int mm = 0, ok = 0, eq = 0, nw = 0;
        for (u64 n = 1; n <= 10000; n++) {
            int bg = b[n];
            bool bwit = (bg == 2 || bg == 4 || bg == 6);
            int sg = (int)gapSmall[n];
            bool swit = (sg > 0);
            if (bwit) nw++;
            bool good = (swit == bwit) && (!bwit || sg >= bg) && (!swit || (sg == 2 || sg == 4 || sg == 6));
            if (good) ok++;
            else { mm++; if (mm <= 20) printf("SMALL CHECK FAIL n=%llu scan_gap=%d b=%d\n", (unsigned long long)n, sg, bg); }
            if (bwit && sg == bg) eq++;
        }
        printf("scan-vs-bfile n<=10000: existence/ineq ok=%d fail=%d ; first-witness-gap equals true a(n) for %d of %d witness n\n", ok, mm, eq, nw);
    }
    return 0;
}
