#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <vector>

#include <omp.h>

struct State {
    std::uint64_t value;
    std::uint64_t witness;
};

struct Result {
    std::uint64_t row;
    std::uint64_t witness;
    std::uint64_t live;
};

static Result binary(std::uint64_t start, std::uint64_t limit) {
    std::vector<State> live;
    std::vector<State> next;
    live.reserve(start / 2 - 1);
    for (std::uint64_t value = 2; value < start; value += 2) {
        live.push_back({value, value});
    }
    std::uint64_t row = start;
    std::uint64_t witness = 0;
    while (row < limit && live.size() > 1) {
        ++row;
        next.clear();
        auto middle = std::lower_bound(live.begin(), live.end(), (row + 1) / 2,
            [](const State &state, std::uint64_t threshold) {
                return state.value < threshold;
            });
        auto left = live.begin();
        auto right = middle;
        while (left != middle && right != live.end()) {
            const std::uint64_t low = 2 * left->value;
            const std::uint64_t high = 2 * right->value - row;
            if (low < high) {
                next.push_back({low, left->witness});
                ++left;
            } else if (high < low) {
                if (high != 0) next.push_back({high, right->witness});
                else witness = right->witness;
                ++right;
            } else {
                next.push_back({low, std::min(left->witness, right->witness)});
                ++left;
                ++right;
            }
        }
        for (; left != middle; ++left) next.push_back({2 * left->value, left->witness});
        for (; right != live.end(); ++right) {
            const std::uint64_t high = 2 * right->value - row;
            if (high != 0) next.push_back({high, right->witness});
            else witness = right->witness;
        }
        live.swap(next);
    }
    if (live.size() == 1) {
        State state = live.front();
        while (row < limit) {
            ++row;
            state.value *= 2;
            if (state.value >= row) state.value -= row;
            if (state.value == 0) return {row, state.witness, 0};
        }
        return {row, state.witness, 1};
    }
    return {row, witness, live.size()};
}

static Result general(std::uint64_t base, std::uint64_t start, std::uint64_t limit) {
    std::vector<State> live;
    for (std::uint64_t value = base; value < start; value += base) {
        live.push_back({value, value});
    }
    std::uint64_t row = start;
    std::uint64_t witness = 0;
    while (row < limit && live.size() > 1) {
        ++row;
        for (State &state : live) state.value = base * state.value % row;
        std::sort(live.begin(), live.end(), [](const State &a, const State &b) {
            if (a.value != b.value) return a.value < b.value;
            return a.witness < b.witness;
        });
        live.erase(std::unique(live.begin(), live.end(), [](const State &a, const State &b) {
            return a.value == b.value;
        }), live.end());
        if (live.front().value == 0) {
            witness = live.front().witness;
            live.erase(live.begin());
        }
    }
    if (live.size() == 1) {
        State state = live.front();
        while (row < limit) {
            ++row;
            state.value = base * state.value % row;
            if (state.value == 0) return {row, state.witness, 0};
        }
        return {row, state.witness, 1};
    }
    return {row, witness, live.size()};
}

int main(int argc, char **argv) {
    if (argc != 6) {
        std::fprintf(stderr, "usage: frontier MAX_OFFSET FIRST_BASE LAST_BASE ROW_LIMIT THREADS\n");
        return 2;
    }
    const std::uint64_t max_offset = std::strtoull(argv[1], nullptr, 10);
    const std::uint64_t first = std::strtoull(argv[2], nullptr, 10);
    const std::uint64_t last = std::strtoull(argv[3], nullptr, 10);
    const std::uint64_t limit = std::strtoull(argv[4], nullptr, 10);
    const int threads = std::atoi(argv[5]);
    if (max_offset < last || first < 2 || first > last || threads < 1 ||
        limit / last < 2 || limit / 2 <= max_offset ||
        limit > std::numeric_limits<std::uint64_t>::max() / last ||
        last > std::uint64_t(std::numeric_limits<std::int64_t>::max())) {
        return 2;
    }
    #pragma omp parallel for schedule(dynamic, 1) num_threads(threads)
    for (std::int64_t base_index = first; base_index <= std::int64_t(last); ++base_index) {
        const std::uint64_t base = base_index;
        const std::uint64_t start = (max_offset / base + 1) * base;
        const Result result = base == 2 ? binary(start, limit) : general(base, start, limit);
        #pragma omp critical
        {
            std::printf("%llu %llu %llu %llu %llu\n",
                static_cast<unsigned long long>(base),
                static_cast<unsigned long long>(start),
                static_cast<unsigned long long>(result.row),
                static_cast<unsigned long long>(result.witness),
                static_cast<unsigned long long>(result.live));
            std::fflush(stdout);
        }
    }
}
