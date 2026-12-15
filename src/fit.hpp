#pragma once

#include "pattern.hpp"

#include <array>
#include <limits>

struct Repeats {
    std::vector<std::vector<int>> groups;
    size_t length{};

    explicit Repeats(std::string_view signs) : length(signs.size()) {
        std::array<int, 128> first{};
        std::array<int, 128> group{};
        for (size_t i = 0; i < length; ++i) {
            auto sign = static_cast<unsigned char>(signs[i]);
            if (first.at(sign) == 0) {
                first[sign] = static_cast<int>(i + 1);
                continue;
            }
            if (group[sign] == 0) {
                groups.push_back({first[sign] - 1});
                group[sign] = static_cast<int>(groups.size());
            }
            groups[group[sign] - 1].push_back(static_cast<int>(i));
        }
    }

    template<class At>
    int cost(At const& at, int limit = std::numeric_limits<int>::max()) const {
        int value = 0;
        for (auto const& indices : groups) {
            if (indices.size() == 2) {
                char a = at(indices[0]), b = at(indices[1]);
                value += a && b && a != b;
            } else {
                std::array<int, 26> counts{};
                int present = 0, most = 0;
                for (int index : indices) {
                    if (auto c = at(index)) {
                        ++present;
                        most = std::max(most, ++counts.at(c - 'A'));
                    }
                }
                value += present - most;
            }
            if (value >= limit) break;
        }
        return value;
    }

    int changes(std::string_view guess) const {
        if (guess.size() != length) throw std::invalid_argument("Incorrect guess length");
        return cost([&](int i) { return guess[i]; });
    }

    int with_gap(std::string_view guess) const {
        if (guess.size() == length) return changes(guess);
        int best = std::numeric_limits<int>::max();
        if (guess.size() == length + 1) {
            for (int skip = 0; skip <= static_cast<int>(length) && best > 0; ++skip)
                best = std::min(best, cost([&](int i) { return guess[i + (i >= skip)]; }, best));
        } else if (guess.size() + 1 == length) {
            for (int skip = 0; skip < static_cast<int>(length) && best > 0; ++skip)
                best = std::min(best, cost([&](int i) { return i == skip ? '\0' : guess[i - (i > skip)]; }, best));
        } else {
            throw std::invalid_argument("At most one gap");
        }
        return best + 1;
    }
};
