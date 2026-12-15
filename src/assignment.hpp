#pragma once

#include "groups.hpp"

namespace assignment {
using Matrix = std::array<std::array<int, 26>, 26>;

inline int maximum(Matrix const& values, int count, int letters = 26) {
    if (count < 0 || count > letters || letters > 26) throw std::invalid_argument("Invalid matching size");
    std::array<int, 27> u{}, v{}, matched{}, previous{};
    for (int i = 1; i <= count; ++i) {
        matched[0] = i;
        int j = 0;
        std::array<int, 27> minimum{};
        std::array<bool, 27> used{};
        minimum.fill(1000000000);
        do {
            used[j] = true;
            int row = matched[j];
            int delta = 1000000000, next = 0;
            for (int k = 1; k <= letters; ++k) {
                if (used[k]) continue;
                int cost = -values[row - 1][k - 1] - u[row] - v[k];
                if (cost < minimum[k]) {
                    minimum[k] = cost;
                    previous[k] = j;
                }
                if (minimum[k] < delta) {
                    delta = minimum[k];
                    next = k;
                }
            }
            for (int k = 0; k <= letters; ++k) {
                if (used[k]) {
                    u[matched[k]] += delta;
                    v[k] -= delta;
                } else {
                    minimum[k] -= delta;
                }
            }
            j = next;
        } while (matched[j]);
        do {
            int p = previous[j];
            matched[j] = matched[p];
            j = p;
        } while (j);
    }
    return v[0];
}

struct Cost {
    int merged{}, distinct{};
    bool operator==(Cost const&) const = default;

    void take(Cost const& other, int gap) {
        merged = std::min(merged, other.merged + gap);
        distinct = std::min(distinct, other.distinct + gap);
    }
};

class Matcher {
    std::string pattern;
    Repeats repeats;
    std::array<int, 128> row{};
    int count{};

    template<class At>
    Cost score(At const& at) const {
        Matrix matrix{};
        std::array<int, 26> maxima{};
        int fixed = 0, total = 0;
        for (size_t index = 0; index < pattern.size(); ++index) {
            char letter = at(index);
            if (!letter) continue;
            int i = row[static_cast<unsigned char>(pattern[index])];
            if (i < 0) continue;
            ++total;
            int value = ++matrix[i][letter - 'A'];
            maxima[i] = std::max(maxima[i], value);
        }
        int free = 0;
        for (auto const& group : repeats.groups) {
            if (uppercase(pattern[group.front()])) continue;
            std::array<int, 26> histogram{};
            int most = 0, observed = 0;
            for (auto index : group)
                if (auto c = at(index)) {
                    ++observed;
                    most = std::max(most, ++histogram[c - 'A']);
                }
            free += observed - most;
        }
        Matrix compressed{};
        int m = 0;
        for (int i = 0; i < count; ++i)
            if (maxima[i]) {
                compressed[m++] = matrix[i];
                fixed += maxima[i];
            }
        return {free + total - fixed, free + total - maximum(compressed, m)};
    }

public:
    explicit Matcher(std::string const& labels) : pattern(labels), repeats(labels) {
        row.fill(-1);
        for (unsigned char c : pattern)
            if (uppercase(c) && row.at(c) < 0) row[c] = count++;
    }

    Cost read(std::string_view word) const {
        if (!std::ranges::all_of(word, [](char c) { return uppercase(c) || c == '.'; }))
            throw std::invalid_argument("Invalid word");
        auto letter = [&](int i) { return word[i] == '.' ? '\0' : word[i]; };
        if (word.size() == pattern.size()) return score(letter);
        Cost best{1000, 1000};
        if (pattern.size() + 1 == word.size()) {
            for (int skip = 0; skip < int(word.size()); ++skip)
                best.take(score([&](int i) { return letter(i + (i >= skip)); }), 1);
        } else if (word.size() + 1 == pattern.size()) {
            for (int skip = 0; skip < int(pattern.size()); ++skip)
                best.take(score([&](int i) { return i == skip ? '\0' : letter(i - (i > skip)); }), 1);
        } else {
            throw std::invalid_argument("Expect at most one gap");
        }
        return best;
    }
};
}
