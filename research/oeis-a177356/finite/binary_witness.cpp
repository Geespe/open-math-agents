#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <immintrin.h>
#include <limits>

#include <omp.h>

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    const std::uint64_t start = std::strtoull(argv[1], nullptr, 10);
    const std::uint64_t limit = std::strtoull(argv[2], nullptr, 10);
    const std::uint64_t count = std::strtoull(argv[3], nullptr, 10);
    const int threads = std::atoi(argv[4]);
    if (start < 4 || start % 2 != 0 || start >= limit || count < 4 || count % 4 != 0 ||
        count > start / 2 || limit > std::uint64_t(std::numeric_limits<std::int64_t>::max()) / 2 ||
        threads < 1) return 2;

    std::atomic<bool> found = false;
    #pragma omp parallel for schedule(dynamic, 1) num_threads(threads)
    for (std::int64_t group = 0; group < static_cast<std::int64_t>(count / 4); ++group) {
        std::int64_t seeds[4];
        for (unsigned lane = 0; lane < 4; ++lane) {
            const std::uint64_t i = 4 * std::uint64_t(group) + lane;
            const auto half = (static_cast<__uint128_t>(start / 2 - 1) * i) / count;
            seeds[lane] = static_cast<std::int64_t>(2 * (1 + half));
        }
        __m256i value = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(seeds));
        __m256i modulus = _mm256_set1_epi64x(static_cast<std::int64_t>(start));
        const __m256i one = _mm256_set1_epi64x(1);
        std::uint64_t row = start;
        while (row < limit && !found.load(std::memory_order_relaxed) && !_mm256_testz_si256(value, value)) {
            const std::uint64_t end = std::min(row + 4096, limit);
            while (row < end) {
                const __m256i doubled = _mm256_add_epi64(value, value);
                const __m256i wrap = _mm256_cmpgt_epi64(doubled, modulus);
                modulus = _mm256_add_epi64(modulus, one);
                value = _mm256_sub_epi64(doubled, _mm256_and_si256(wrap, modulus));
                ++row;
            }
        }
        if (row == limit && !_mm256_testz_si256(value, value) && !found.exchange(true)) {
            std::int64_t states[4];
            _mm256_storeu_si256(reinterpret_cast<__m256i *>(states), value);
            for (unsigned lane = 0; lane < 4; ++lane) {
                if (states[lane] != 0) {
                    std::printf("%llu %lld %llu %lld\n", static_cast<unsigned long long>(start),
                        static_cast<long long>(seeds[lane]), static_cast<unsigned long long>(row),
                        static_cast<long long>(states[lane]));
                }
            }
        }
    }
    if (!found) std::puts("No sampled seed survived to the requested modulus.");
}
