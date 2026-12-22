#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <immintrin.h>
#include <limits>
#include <vector>

static void map_interval(const std::vector<std::uint64_t> &in, std::vector<std::uint64_t> &out,
    std::uint64_t first, std::uint64_t last, std::uint64_t carry, std::uint64_t subtract) {
    for (std::uint64_t u = first; u < last; u += 16) {
        const unsigned count = static_cast<unsigned>(std::min<std::uint64_t>(16, last - u));
        const unsigned offset = u % 64;
        std::uint64_t src = in[u / 64] >> offset;
        if (offset + count > 64) src |= in[u / 64 + 1] << (64 - offset);
        src &= (1ULL << count) - 1;
        if (src == 0) continue;
        const std::uint64_t v = 4 * u + carry - subtract;
        const unsigned shift = v % 64;
        const std::uint64_t separated = _pdep_u64(src, 0x1111111111111111ULL);
        out[v / 64] |= separated << shift;
        if (shift + 4 * (count - 1) >= 64) out[v / 64 + 1] |= separated >> (64 - shift);
    }
}

static std::vector<std::uint32_t> dense_phase(std::uint64_t &k, std::uint64_t limit) {
    std::vector<std::uint64_t> in((k + 63) / 64, UINT64_MAX);
    std::vector<std::uint64_t> out;
    in[0] &= ~1ULL;
    if (k % 64 != 0) in.back() &= (1ULL << (k % 64)) - 1;
    std::uint64_t count = k - 1;
    while (2 * k < limit && count > std::max<std::uint64_t>(1024, k / 32)) {
        const std::uint64_t modulus = k + 1;
        const std::uint64_t split = k / 2 + 1;
        out.assign((modulus + 63) / 64, 0);
        for (std::uint64_t carry = 0; carry <= 1; ++carry) {
            const std::uint64_t lo = carry == 0 ? 0 : split;
            const std::uint64_t hi = carry == 0 ? split : k;
            for (std::uint64_t digit = 0; digit < 4; ++digit) {
                const std::uint64_t subtract = digit * modulus;
                const std::uint64_t first = std::max(lo, (subtract + 3 - carry) / 4);
                const std::uint64_t last = std::min(hi, (subtract + modulus + 3 - carry) / 4);
                map_interval(in, out, first, last, carry, subtract);
            }
        }
        out[0] &= ~1ULL;
        in.swap(out);
        ++k;
        count = 0;
        for (const std::uint64_t word : in) count += std::popcount(word);
    }

    std::vector<std::uint32_t> live;
    live.reserve(count);
    for (std::uint64_t index = 0; index < in.size(); ++index) {
        std::uint64_t word = in[index];
        while (word != 0) {
            live.push_back(static_cast<std::uint32_t>(64 * index + std::countr_zero(word)));
            word &= word - 1;
        }
    }
    return live;
}

// At even modulus 2k store u = z/2. An odd modulus cannot kill a
// positive residue, and the next even modulus gives (4u+[2u>k]) mod (k+1).
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const std::uint64_t start = std::strtoull(argv[1], nullptr, 10);
    const std::uint64_t limit = std::strtoull(argv[2], nullptr, 10);
    if (start < 4 || start % 2 != 0 || limit % 2 != 0 || start >= limit ||
        limit / 2 > std::numeric_limits<std::uint32_t>::max()) return 2;

    std::uint64_t k = start / 2;
    std::vector<std::uint32_t> live = dense_phase(k, limit);
    std::vector<std::uint32_t> next;
    std::vector<std::uint64_t> bits((k + 63) / 64);

    while (2 * k < limit && live.size() > 1) {
        next.clear();
        if (live.size() > 64) {
            bits.resize((k + 64) / 64);
            for (const std::uint32_t u : live) {
                const auto v = static_cast<std::uint32_t>((4ULL * u + (2ULL * u > k)) % (k + 1));
                if (v == 0) continue;
                auto &word = bits[v / 64];
                const std::uint64_t bit = 1ULL << (v % 64);
                if ((word & bit) == 0) {
                    word |= bit;
                    next.push_back(v);
                }
            }
            for (const std::uint32_t v : next) bits[v / 64] = 0;
        } else {
            for (const std::uint32_t u : live) {
                const auto v = static_cast<std::uint32_t>((4ULL * u + (2ULL * u > k)) % (k + 1));
                if (v != 0 && std::find(next.begin(), next.end(), v) == next.end()) next.push_back(v);
            }
        }
        live.swap(next);
        ++k;
    }
    if (live.size() == 1) {
        std::uint64_t u = live.front();
        while (2 * k < limit && u != 0) {
            u = (4 * u + (2 * u > k)) % (k + 1);
            ++k;
        }
        if (u == 0) live.clear();
    }
    std::printf("%llu %llu %llu\n", static_cast<unsigned long long>(start),
        static_cast<unsigned long long>(2 * k), static_cast<unsigned long long>(live.size()));
}
