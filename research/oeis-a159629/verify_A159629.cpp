// Finite experiments for https://oeis.org/A159629
// Build with g++ -O3 -std=c++17 verify_A159629.cpp -o verify_A159629
// Run with optional last block root K (defaults to 20000).
// W_k is the list of c(n) for k^2 < n < (k+1)^2.
// All reported ranges are finite. No extrapolation is used in the scan.

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using I = std::int64_t;
using Labels = std::vector<std::uint8_t>;

I sq(I x) { return x * x; }

I root(I n) {
    I r = static_cast<I>(std::sqrt(static_cast<double>(n)));
    while (sq(r) > n) --r;
    while (sq(r + 1) <= n) ++r;
    return r;
}

void check(bool test, const char *message) {
    if (!test) throw std::runtime_error(message);
}

// Lagrange bounds c by four. Legendre characterizes exactly the four-square
// case as 4^a (8b+7). Enumerate sums of two positive squares, and finally
// overwrite perfect squares. Store only the inclusive interval [lo,hi].
Labels labels(I lo, I hi) {
    check(1 <= lo && lo <= hi && hi - lo < 80000000, "Invalid segment");
    Labels out(hi - lo + 1, 3);
    for (I power = 1; 7 * power <= hi; power *= 4) {
        I step = 8 * power;
        I first = lo + (7 * power + step - lo % step) % step;
        for (I n = first; n <= hi; n += step) out[n - lo] = 4;
    }
    for (I y = 1; 2 * sq(y) <= hi; ++y) {
        I x = lo > 2 * sq(y) ? root(lo - sq(y) - 1) + 1 : y;
        for (; sq(x) + sq(y) <= hi; ++x) out[sq(x) + sq(y) - lo] = 2;
    }
    for (I r = root(lo - 1) + 1; sq(r) <= hi; ++r) out[sq(r) - lo] = 1;
    return out;
}

// Independent method using c(n)=1+min c(n-r^2) for 1<=r^2<=n.
Labels dynamic_labels(I last) {
    Labels out(last + 1, 255);
    out[0] = 0;
    for (I n = 1; n <= last; ++n)
        for (I r = 1; sq(r) <= n; ++r)
            out[n] = std::min<int>(out[n], 1 + out[n - sq(r)]);
    return out;
}

I step(const Labels &ref, I y, I n) {
    do { ++y; } while (ref.at(y) != ref.at(n));
    return y;
}

void small_tests(const Labels &ref) {
    I end = static_cast<I>(ref.size()) - 1;
    for (I lo = 1; lo <= end; lo += 997) {
        auto part = labels(lo, std::min(end, lo + 996));
        check(std::equal(part.begin(), part.end(), ref.begin() + lo),
              "Segmented labels disagree with minimum-square dynamic program");
    }
    const int published[] = {
        4,5,6,9,10,11,15,17,25,26,27,30,32,33,39,49,50,52,54,58,59,62,
        63,66,81,82,83,87,89,91,92,97,99,101,102,121,122,123,124,125,128,
        129,131,132,136,138,143,147,169,170,171,173,178,179,183,184,186,
        193,195,199,200,201,207
    };
    I y = 4, n = 1;
    for (int z : published) {
        check(y == z, "OEIS prefix mismatch");
        y = step(ref, y, ++n);
    }
    std::cout << "Verified labels through " << end << " and all 63 OEIS terms.\n";
    std::cout << "First equal index for seeds m=3,...,24\n";
    for (I m = 3; m <= 24; ++m) {
        I a = 4, b = sq(m);
        n = 1;
        while (a != b) {
            ++n;
            a = step(ref, a, n);
            b = step(ref, b, n);
        }
        std::cout << m << " -> " << n << '\n';
    }
}

// Greedy embedding gives the earliest endpoint of the interior word.
// There are no perfect squares inside W_k. The next matched label is 1,
// so the next square root is exactly 1 + floor(sqrt(endpoint)).
I advance(const Labels &input, I input_lo, const Labels &output, I output_lo,
          I k, I r) {
    I cursor = sq(r) - output_lo;
    check(cursor >= 0, "Output below segment");
    for (I n = sq(k) + 1; n < sq(k + 1); ++n) {
        auto want = input.at(n - input_lo);
        do { ++cursor; } while (output.at(cursor) != want);
    }
    return root(cursor + output_lo) + 1;
}

int main(int argc, char **argv) try {
    I K = argc > 1 ? std::stoll(argv[1]) : 20000;
    check(1 <= K && K <= 20000, "Specify last block root in 1..20000");
    auto ref = dynamic_labels(100000);
    small_tests(ref);
    I a = 2, b = 25, last_fit = 0, fits = 0, last_exception = 0;
    I direct_a = sq(a), direct_b = sq(b);
    for (I lo = 1; lo <= K; lo += 64) {
        I hi = std::min(K, lo + 63);
        I low = sq(std::min({a, b, 2 * lo + 1}));
        auto in = labels(sq(lo), sq(hi + 1));
        // This allocation is not a bound assumed for the walks. Bounds-checked
        // accesses abort the test if any scan exceeds the reserved interval.
        auto out = labels(low, sq(std::max({a, b, 2 * lo + 1}) + 2*(hi-lo) + 8));
        for (I k = lo; k <= hi; ++k) {
            if (a != 2*k - 4 || b != 2*k) last_exception = k;
            a = advance(in, sq(lo), out, low, k, a);
            b = advance(in, sq(lo), out, low, k, b);
            I next = advance(in, sq(lo), out, low, k, 2*k + 1);
            if (next == 2*k + 2) {
                ++fits;
                last_fit = k;
            }
            if (k <= 125) {
                I trial = sq(2*k + 1);
                for (I n = sq(k) + 1; n <= sq(k + 1); ++n) {
                    direct_a = step(ref, direct_a, n);
                    direct_b = step(ref, direct_b, n);
                    trial = step(ref, trial, n);
                }
                check(direct_a == sq(a) && direct_b == sq(b) && trial == sq(next),
                      "Block scan disagrees with direct scan");
            }
        }
    }
    if (a != 2*(K+1) - 4 || b != 2*(K+1)) last_exception = K + 1;
    std::cout << "Direct scan agrees for blocks 1.." << std::min<I>(K,125) << ".\n";
    std::cout << "W_k fits in W_(2k+1) for " << fits << " of " << K
              << " blocks. Last success k = " << last_fit << ".\n";
    if (last_exception <= K)
        std::cout << "Roots 2k-4 and 2k for every " << last_exception + 1
                  << " <= k <= " << K + 1 << ".\n";
    std::cout << "At n = " << sq(K + 1) << ", S_2 = " << sq(a)
              << ", S_25 = " << sq(b) << ".\n";
    if (a != b) std::cout << "No meeting up to that index (equality persists).\n";

    // Test which seed first clears the barrier just after the last success.
    // A theoretical sufficient seed is R+2 since the root grows by >=1.
    I R = last_fit + 1;
    if (R <= 125) {
        for (I m = 3; m <= R + 2; ++m) {
            I at = sq(m);
            for (I n = 2; n <= sq(R); ++n) at = step(ref, at, n);
            if (at >= sq(2*R + 1)) {
                std::cout << "Smallest m >= 3 reaching root >= " << 2*R+1
                          << " at k = " << R << " is " << m
                          << ", with root " << root(at) << ".\n";
                break;
            }
        }
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr << "Incomplete verification: " << e.what() << '\n';
    return 1;
}
