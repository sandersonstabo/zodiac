#pragma once

#include "edits.hpp"
#include "../clues.hpp"

namespace edits {

struct Alignment {
    Groups groups;
    int lower;
};

struct Reading {
    std::vector<Alignment> choices;
    int minimum;
    int gap;
};

inline Reading align(Model const& model, std::string const& guess, unsigned start, unsigned size, int limit,
                     Bits locked = 0) {
    if (!size || size > 64 || start > 64 - size || limit < 0 || limit > 64)
        throw std::invalid_argument("Invalid alignment bounds");
    Reading result{{}, limit + 1, int(guess.size() != size)};
    if (guess.size() + 1 < size || guess.size() > size + 1) return result;
    auto add = [&](std::string const& aligned) {
        auto groups = read(aligned, start);
        int lower = result.gap + model.minimum(groups, limit - result.gap, locked).changes;
        if (lower <= limit) {
            result.minimum = std::min(result.minimum, lower);
            result.choices.push_back({groups, lower});
        }
    };
    if (!result.gap) add(guess);
    else if (limit && !(locked & ((~Bits{} >> (64 - size)) << start))) {
        if (guess.size() < size) {
            for (unsigned i = 0; i < size; ++i) add(guess.substr(0,i) + "." + guess.substr(i));
        } else {
            for (unsigned i = 0; i < guess.size(); ++i)
                if (!i || guess[i] != guess[i-1]) add(guess.substr(0,i) + guess.substr(i+1));
        }
    }
    return result;
}

inline int cost(Model const& model, Reading const& a, Reading const& b, int limit, Bits locked = 0,
                bool verify = false) {
    int best = limit + 1;
    int gap = a.gap + b.gap;
    for (auto const& x : a.choices) {
        if (x.lower + b.minimum >= best) continue;
        for (auto const& y : b.choices) {
            if (x.lower + y.lower >= best) continue;
            auto letters = combine(x.groups,y.groups);
            auto attempt = model.minimum(letters, best - 1 - gap, locked);
            if (gap + attempt.changes < best) {
                if (verify) model.witness(letters, attempt);
                best = gap + attempt.changes;
                if (best == a.minimum + b.minimum) return best;
            }
        }
    }
    return best;
}

using Histogram = std::array<uint64_t, 4>;

struct Pool {
    Histogram counts{};
    std::vector<Reading> entries;

    Pool(Model const& model, history::Strings const& guesses, unsigned start, unsigned size, int limit, Bits locked) {
        if (limit < 0 || limit > 3) throw std::invalid_argument("Invalid histogram range");
        for (auto const& s : guesses) {
            auto row = align(model, s, start, size, limit, locked);
            if (row.minimum > limit) continue;
            ++counts[row.minimum];
            entries.push_back(std::move(row));
        }
    }
};

struct Summary {
    Histogram pairs{}, short_hits{}, long_hits{};

    Summary(Model const& model, Pool const& a, Pool const& b, int limit, Bits locked, bool verify) {
        if (limit < 0 || limit > 3) throw std::invalid_argument("Invalid histogram range");
        std::vector<int> minimum(b.entries.size(), limit + 1);
        for (auto const& x : a.entries) {
            int closest = limit + 1;
            for (size_t j = 0; j < b.entries.size(); ++j) {
                auto const& y = b.entries[j];
                if (x.minimum + y.minimum > limit) continue;
                int n = cost(model,x,y,limit,locked,verify);
                if (n > limit) continue;
                ++pairs[n];
                minimum[j] = std::min(minimum[j], n);
                closest = std::min(closest,n);
            }
            if (closest <= limit) ++short_hits[closest];
        }
        for (int n : minimum) if (n <= limit) ++long_hits[n];
    }
};

}
