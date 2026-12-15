#pragma once

#include "fit.hpp"

namespace slips {
inline char sound(char letter) {
    return "01230120022455012623010202"[letter - 'A'];
}

struct Cost {
    int errors{};
    int similar{};
    int penalty() const { return 6 * errors - similar; }
    bool better(Cost other) const {
        return errors < other.errors || (errors == other.errors && similar > other.similar);
    }
};

template<class At>
inline Cost measure(Repeats const& pattern, At const& at, int gap = 0, int limit = 2) {
    Cost result{gap};
    for (auto const& group : pattern.groups) {
        if (group.size() == 2) {
            char a = at(group[0]), b = at(group[1]);
            if (a && b && a != b) {
                ++result.errors;
                result.similar += sound(a) == sound(b);
            }
        } else {
            Cost best{static_cast<int>(group.size()) + 1};
            for (auto i : group) {
                char chosen = at(i);
                if (!chosen) continue;
                Cost candidate;
                for (auto j : group) {
                    char value = at(j);
                    if (!value || value == chosen) continue;
                    ++candidate.errors;
                    candidate.similar += sound(chosen) == sound(value);
                }
                if (candidate.better(best)) best = candidate;
                if (!best.errors) break;
            }
            result.errors += best.errors;
            result.similar += best.similar;
        }
        if (result.errors > limit) break;
    }
    return result;
}

inline Cost evaluate(Repeats const& pattern, std::string_view guess, int limit = 2) {
    int n = static_cast<int>(pattern.length);
    int delta = static_cast<int>(guess.size()) - n;
    if (!delta) return measure(pattern, [&](int i) { return guess[i]; }, 0, limit);
    Cost best{limit + 1};
    if (delta == 1) {
        for (int skip = 0; skip <= n && best.errors > 1; ++skip) {
            auto cost = measure(pattern, [&](int i) { return guess[i + (i >= skip)]; }, 1, limit);
            if (cost.better(best)) best = cost;
        }
    } else if (delta == -1) {
        for (int skip = 0; skip < n && best.errors > 1; ++skip) {
            auto cost = measure(pattern, [&](int i) { return i == skip ? '\0' : guess[i - (i > skip)]; }, 1, limit);
            if (cost.better(best)) best = cost;
        }
    }
    return best;
}
}
