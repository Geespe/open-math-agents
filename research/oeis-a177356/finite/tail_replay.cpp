#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>

// Use a 64-bit fixed-point reciprocal within each batch. The accepted
// remainder is computed exactly and checked to lie in [0, modulus).
int main(int argc, char **argv) {
    if (argc != 5) return 2;
    const auto base = static_cast<std::int64_t>(std::strtoll(argv[1], nullptr, 10));
    const auto start = static_cast<std::int64_t>(std::strtoll(argv[2], nullptr, 10));
    const auto seed = static_cast<std::int64_t>(std::strtoll(argv[3], nullptr, 10));
    const auto limit = static_cast<std::int64_t>(std::strtoll(argv[4], nullptr, 10));
    if (base < 2 || base > 1000000 || start < base || seed <= 0 || seed >= start ||
        limit <= start || limit > std::numeric_limits<std::int64_t>::max() / (base + 256)) return 2;
    std::int64_t value = seed;
    std::int64_t row = start;
    const auto report = [&] {
        std::printf("%lld %lld %lld %lld %lld\n", static_cast<long long>(base),
            static_cast<long long>(start), static_cast<long long>(seed),
            static_cast<long long>(row), static_cast<long long>(value));
        std::fflush(stdout);
    };
    constexpr std::int64_t spacing = 10000000000LL;
    std::int64_t checkpoint = (start / spacing + 1) * spacing;
    if (base == 2) {
        while (row < limit && value != 0) {
            const std::int64_t end = std::min(checkpoint, limit);
            while (row < end && value != 0) {
                ++row;
                value *= 2;
                if (value >= row) value -= row;
            }
            if (row == checkpoint && row < limit && value != 0) {
                report();
                checkpoint += spacing;
            }
        }
        report();
        return 0;
    }
    while (row < limit && value != 0) {
        const auto divisor = static_cast<std::uint64_t>(row + 1);
        const std::int64_t end = std::min({row + std::min<std::int64_t>(256, (row + 1) / 2), limit, checkpoint});
        auto scale = static_cast<std::uint64_t>((static_cast<__uint128_t>(base) << 64) / divisor);
        const std::uint64_t delta = scale / divisor;
        while (row < end && value != 0) {
            ++row;
            const std::int64_t product = base * value;
            const auto quotient = static_cast<std::int64_t>((static_cast<__uint128_t>(value) * scale) >> 64);
            std::int64_t remainder = product - quotient * row;
            if (remainder < 0) remainder += row;
            else if (remainder >= row) remainder -= row;
            if (remainder < 0 || remainder >= row) remainder = product % row;
            value = remainder;
            scale -= delta;
        }
        if (row == checkpoint && row < limit && value != 0) {
            report();
            checkpoint += spacing;
        }
    }
    report();
}
