#pragma once

#include "../pattern.hpp"
#include <array>
#include <bit>
#include <cstdint>
#include <map>
#include <numeric>

namespace separators {
using Weight = unsigned __int128;
using Pair = std::pair<unsigned,unsigned>;
using Matching = std::array<Pair,3>;
using Names = std::map<std::string,uint64_t>;
using Initials = std::array<uint64_t,26>;

constexpr Matching observed{{{0,8},{2,7},{5,9}}};

inline std::string render(Weight n) {
    std::string value;
    do {
        value += static_cast<char>('0'+n%10);
        n /= 10;
    } while (n);
    std::ranges::reverse(value);
    return value;
}

template<class Emit>
void enumerate(Emit emit) {
    Matching pairs;
    auto extend = [&](auto& self, unsigned i, unsigned first, unsigned used) -> void {
        if (i == pairs.size()) {
            emit(pairs);
            return;
        }
        for (unsigned a = first; a < 9; ++a) {
            if (used & (1u << a)) continue;
            for (unsigned b = a+1; b < 10; ++b) {
                if (used & (1u << b)) continue;
                pairs[i] = {a,b};
                self(self,i+1,a+1,used | (1u << a) | (1u << b));
            }
        }
    };
    extend(extend,0,0,0);
}

inline bool cross(Matching const& links) {
    return links[1].first < 4 && links[2].first >= 4 && links[2].first < 6 &&
           std::ranges::all_of(links,[](Pair p) { return p.second >= 6; });
}

inline bool same_ends(Matching const& links) {
    unsigned ends = 0;
    for (auto [a,b] : links) ends |= 1u << b;
    return links[0].first == 0 && links[1].first == 2 && links[2].first == 5 && ends == (7u << 7);
}

struct Cohort {
    std::string name;
    Names first, last;
    Initials initials{};

    Weight total() const {
        auto sum = [](Names const& list) {
            Weight n = 0;
            for (auto const& entry : list) n += entry.second;
            return n;
        };
        auto initial = std::accumulate(initials.begin(),initials.end(),Weight{});
        return sum(first)*sum(last)*initial*initial;
    }
};

struct Side {
    std::vector<Pair> within;
    std::vector<unsigned> loaded, linked;

    std::vector<Weight> bucket(Names const& words, Initials const& initials) const {
        unsigned size = 1;
        for (unsigned i = 0; i < linked.size(); ++i) size *= 26;
        std::vector<Weight> values(size);
        for (auto const& [word,count] : words) {
            if (std::ranges::any_of(within,[&](Pair p) { return word[p.first] != word[p.second]; })) continue;
            Weight amount = count;
            for (unsigned i : loaded) amount *= initials[word[i]-'A'];
            unsigned key = 0;
            for (unsigned j : linked) key = 26*key + (word[j]-'A');
            values[key] += amount;
        }
        return values;
    }
};

inline Weight weight(Cohort const& sample, Matching const& links) {
    Side first, last;
    unsigned free = 2;
    Weight factor = 1;
    for (auto [a,b] : links) {
        if (b < 4) first.within.emplace_back(a,b);
        else if (a >= 6) last.within.emplace_back(a-6,b-6);
        else if (a < 4 && b >= 6) {
            first.linked.push_back(a);
            last.linked.push_back(b-6);
        } else if (a < 4) {
            first.loaded.push_back(a);
            --free;
        } else if (b >= 6) {
            last.loaded.push_back(b-6);
            --free;
        } else {
            factor = 0;
            for (auto n : sample.initials) factor += Weight(n)*n;
            free = 0;
        }
    }
    for (unsigned i = 0; i < free; ++i)
        factor *= std::accumulate(sample.initials.begin(),sample.initials.end(),Weight{});
    auto left = first.bucket(sample.first,sample.initials);
    auto right = last.bucket(sample.last,sample.initials);
    Weight product = 0;
    for (unsigned i = 0; i < left.size(); ++i) product += left[i]*right[i];
    return factor*product;
}
}
