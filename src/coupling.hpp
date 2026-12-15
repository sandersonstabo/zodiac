#pragma once

#include "fit.hpp"

#include <array>
#include <cstdint>
#include <string_view>

namespace coupling {
inline constexpr std::string_view shared = "AEM[z";
inline constexpr uint32_t wildcard = (1U << 26) - 1;
inline constexpr int beyond = 3;

struct Alignment {
    std::array<uint32_t, 5> allowed{};
    int cost{};
    bool operator==(Alignment const&) const = default;
};

struct Evidence {
    std::vector<Alignment> offsets;
    int minimum = beyond;
    bool gap{};

    void add(Alignment possible) {
        if (possible.cost >= beyond || std::ranges::find(offsets, possible) != offsets.end()) return;
        minimum = std::min(minimum, possible.cost);
        offsets.push_back(possible);
    }
};

class Layout {
    Repeats repeats;
    std::array<std::array<int, 2>, 5> indices{};

    template<class At>
    void record(Evidence& evidence, At const& at) const {
        auto cost = int(evidence.gap) + repeats.cost(at, beyond - int(evidence.gap));
        if (cost >= beyond) return;
        Alignment line{{}, cost};
        for (size_t k = 0; k < shared.size(); ++k) {
            uint32_t mask = 0;
            for (int i : indices[k]) {
                if (i < 0) continue;
                if (char c = at(i)) mask |= (1U << (c - 'A'));
            }
            line.allowed[k] = mask ? mask : wildcard;
        }
        evidence.add(line);
    }

public:
    explicit Layout(std::string_view signs) : repeats(signs) {
        if (signs.size() != 13 && signs.size() != 32) throw std::invalid_argument("Bad layout width");
        for (size_t k = 0; k < shared.size(); ++k) {
            auto pos = signs.find(shared[k]);
            if (pos == std::string_view::npos) throw std::invalid_argument("Missing shared sign");
            auto again = signs.find(shared[k], pos + 1);
            if (again != std::string_view::npos &&
                (signs.size() == 32 || signs.find(shared[k], again + 1) != std::string_view::npos))
                throw std::invalid_argument("Unsupported shared group");
            indices[k] = {static_cast<int>(pos), again == std::string_view::npos ? -1 : static_cast<int>(again)};
        }
    }

    Evidence read(std::string_view guess) const {
        if (!std::ranges::all_of(guess, uppercase)) throw std::invalid_argument("Guess must be normalized");
        return partial(guess);
    }

    Evidence partial(std::string_view guess) const {
        Evidence evidence;
        int delta = static_cast<int>(guess.size()) - static_cast<int>(repeats.length);
        if (delta < -1 || delta > 1) return evidence;
        if (!std::ranges::all_of(guess, [](char c) { return uppercase(c) || c == '.'; }))
            throw std::invalid_argument("Invalid partial guess");
        auto letter = [&](int i) { return guess[i] == '.' ? '\0' : guess[i]; };
        evidence.gap = delta != 0;
        if (delta == 0) {
            record(evidence, letter);
        } else if (delta == 1) {
            for (int j = 0; j <= static_cast<int>(repeats.length); ++j)
                record(evidence, [&](int i) { return letter(i + (i >= j)); });
        } else {
            for (int j = 0; j < static_cast<int>(repeats.length); ++j)
                record(evidence, [&](int i) { return i == j ? '\0' : letter(i - (i > j)); });
        }
        return evidence;
    }
};

inline int disagreements(Alignment const& left, Alignment const& right, unsigned mask = 31U) {
    int cost = left.cost + right.cost;
    for (size_t k = 0; k < shared.size(); ++k)
        cost += ((mask >> k) & 1U) && !(left.allowed[k] & right.allowed[k]);
    return cost;
}

inline int distance(Evidence const& left, Evidence const& right, unsigned mask = 31U) {
    int base = left.minimum + right.minimum;
    if (base >= beyond) return beyond;
    if (!mask) return base;
    int best = beyond;
    for (auto const& x : left.offsets) {
        for (auto const& y : right.offsets) {
            if (x.cost + y.cost >= best) continue;
            best = std::min(best, disagreements(x, y, mask));
            if (best == base) return best;
        }
    }
    return best;
}
}
