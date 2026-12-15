#pragma once

#include <array>
#include <cstdint>
#include <vector>
#include <cstddef>

using Sizes = std::array<unsigned, 27>;

struct Demand {
    size_t minimum;
    bool closed;
};

inline uint64_t assign(std::vector<Demand> const& demands, size_t start, Sizes& available) {
    if (start == demands.size()) return 1;
    auto [minimum, closed] = demands[start];
    uint64_t total = 0;
    for (auto size = minimum; size <= (closed ? minimum : available.size() - 1); ++size) {
        auto count = available[size];
        if (!count) continue;
        --available[size];
        total += count * assign(demands, start + 1, available);
        ++available[size];
    }
    return total;
}
