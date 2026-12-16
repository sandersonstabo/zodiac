#pragma once

#include "spelling.hpp"

namespace runs::inverse {
using Mask = std::uint32_t;
using Profiles = std::array<Alphabet,2>;

enum Method : unsigned {
    Copy, Bridge, Cycle, Either, Five, Six, PlusCycle, PlusEither, PlusFive, PlusSix, Methods
};

inline constexpr std::array<View,Methods> names{
    "copy","bridge","cycles","short","five","six","cycles-pad","short-pad","five-pad","six-pad"
};

inline constexpr std::array<std::pair<unsigned,unsigned>,3> pairs{{{0,25},{1,31},{5,13}}};
inline constexpr Mask skips = 1u | 2u | (1u<<25) | (1u<<31) | (1u<<5) | (1u<<13);

struct Verdict {
    Mask methods{};
    std::array<Mask,2> choices{};

    bool has(Method method) const {
        return methods & (1u << method);
    }
};

inline Mask bit(char a) {
    return 1u << symbol(a);
}

inline Mask distinct(View t) {
    Mask seen = 0;
    for (char a:t) seen |= bit(a);
    return seen;
}

inline Text infer(View y, char k) {
    return {y[8],y[26],y[27],y[28],y[29],k,y[29],y[9],y[29],y[7],y[27],y[8],y[9]};
}

inline unsigned miss(View y) {
    return (y[0]!=y[25]) + (y[1]!=y[31]) + (y[5]!=y[13]);
}

struct Inventory {
    Profiles common{}, exact{};

    Inventory(Alphabet const& p, Alphabet const& q) {
        for (unsigned i=0;i<26;++i) for (unsigned j=0;j<=1;++j) {
            auto a=std::max(p[i],Size(j)), b=std::max(q[i],Size(j));
            common[j][i]=std::min(a,b);
            exact[j][i]=a==b?a:0;
        }
    }

    Verdict check(View y) const {
        if (y.size()!=32 || miss(y)) return {};
        Verdict result{1u << Copy};
        auto shared=distinct(y.substr(7,3)) | bit(y[26]) | bit(y[28]);
        auto known=shared | bit(y[27]) | bit(y[29]);
        bool linked=y[8]==y[0] && std::popcount(known)==7;
        if (linked) result.methods |= 1u<<Bridge;
        unsigned permitted=3;
        for (auto [i,j]:pairs) {
            auto a=symbol(y[i]);
            if (!exact[1][a]) return result;
            auto gap=std::count(y.data()+i,y.data()+j,y[i]);
            if (gap!=exact[1][a]) return result;
            if (gap!=exact[0][a]) permitted&=2;
        }
        Alphabet counts{};
        for (char a:y) ++counts[symbol(a)];
        for (auto [i,j]:pairs) --counts[symbol(y[j])];
        std::array<Mask,2> spare{};
        for (unsigned a=0;a<26;++a) {
            if (counts[a]>common[1][a]) return result;
            if (counts[a]>common[0][a]) permitted&=2;
            for (unsigned j=0;j<2;++j) if (counts[a]<common[j][a]) spare[j]|=1u<<a;
        }
        for (unsigned j=0;j<2;++j) if (permitted & (1u<<j)) {
            unsigned more=j?4:0;
            result.methods|=1u<<(Cycle+more);
            if (std::popcount(shared)!=5 || std::popcount(spare[j]&~shared)<3) continue;
            result.methods|=1u<<(Either+more);
            auto extra=spare[j]&~known;
            if (!linked || !(spare[j]&bit(y[27])) || !(spare[j]&bit(y[29])) || !extra) continue;
            result.methods|=1u<<(Five+more);
            result.choices[j]=extra;
            if (extra & bit(y[30])) result.methods|=1u<<(Six+more);
        }
        return result;
    }
};

template<class F>
void substitutions(Text& y, unsigned start, unsigned budget, F const& visit) {
    if (!budget) {
        visit(y);
        return;
    }
    for (unsigned i=start;i<32;++i) if (!(skips & (1u<<i))) {
        char a=y[i];
        for (char b='A'; b<='Z'; ++b) if (a!=b) {
            y[i]=b;
            substitutions(y,i+1,budget-1,visit);
        }
        y[i]=a;
    }
}

template<class F>
void repair(Text& y, unsigned pair, unsigned need, unsigned budget, F const& visit) {
    if (pair==pairs.size()) {
        substitutions(y,0,budget,visit);
        return;
    }
    auto [i,j]=pairs[pair];
    char a=y[i], b=y[j];
    unsigned rest=need-(a!=b);
    auto branch=[&](char letter,unsigned cost) {
        y[i]=y[j]=letter;
        repair(y,pair+1,rest,budget-cost,visit);
    };
    branch(a,a!=b);
    if (a!=b) branch(b,1);
    if (budget>=rest+2) for (char c='A';c<='Z';++c) if (c!=a && c!=b) branch(c,2);
    y[i]=a;
    y[j]=b;
}

template<class F>
void atDistance(View text, unsigned changes, F const& visit) {
    if (text.size()!=32 || changes>32) throw std::invalid_argument("Invalid span or radius");
    auto need=miss(text);
    if (need>changes) return;
    Text y(text);
    repair(y,0,need,changes,visit);
}

}
