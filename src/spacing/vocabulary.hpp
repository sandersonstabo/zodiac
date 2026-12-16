#pragma once

#include "lexicon.hpp"
#include <numeric>

namespace spacing {
inline Weight sum(Frequencies const& values) {
    Weight total = 0;
    for (auto const& [word,count] : values) {
        if (std::numeric_limits<Weight>::max()-total < count)
            throw std::overflow_error("Invalid token total");
        total += count;
    }
    return total;
}

inline void combine(Frequencies& original, Frequencies const& extra, Weight ratio) {
    Weight a = sum(original), b = sum(extra);
    auto limit = std::numeric_limits<Weight>::max();
    if (!a || !b || !ratio || b > limit/ratio) throw std::invalid_argument("Invalid composition");
    auto normalizer = std::gcd(ratio*b,a);
    auto scale = ratio*b/normalizer;
    auto fresh = a/normalizer;
    if (a > limit/scale || b > (limit-a*scale)/fresh) throw std::overflow_error("Count overflow");
    for (auto& [word,count] : original) count *= scale;
    for (auto const& [word,count] : extra) original[word] += count*fresh;
}

inline Frequencies data(int argc, char** argv) {
    auto primary = training(argv[1]);
    if (argc == 2) return primary;
    std::ifstream table(argv[2]);
    Frequencies contemporary, early;
    std::string token, previous;
    Weight a, b;
    while (table >> token) {
        if (!(table >> a >> b) || !std::ranges::all_of(token,capital) || token <= previous || (!a && !b))
            throw std::invalid_argument("Incorrect token table");
        previous = token;
        if (a) contemporary.emplace(token,a);
        if (b) early.emplace(token,b);
    }
    if (!table.eof() || sum(contemporary) != 804289 || sum(early) != 1900)
        throw std::invalid_argument("Incorrect training set");
    combine(primary,contemporary,4);
    if (argc == 4) {
        if (std::string_view(argv[3]) != "writer") throw std::invalid_argument("Unknown word table");
        combine(primary,early,3);
    }
    return primary;
}
}
