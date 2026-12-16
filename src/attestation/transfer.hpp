#pragma once

#include "positions.hpp"
#include <algorithm>
#include <map>
#include <set>

namespace attestation::transfer {
using positions::Sites;
using positions::signs;
using Bits=__uint128_t;
using View=std::string_view;
using Path=std::array<int,7>;
inline constexpr Path folded{4,1,0,2,3,0,2};
inline constexpr Path original=positions::shortPath;

struct Cycles {
    using Relation=std::array<std::array<Bits,32>,32>;
    Relation equal{},next{};
    Bits eligible=0;

    bool add(View order, View spelling, Bits bit) {
        if (order.size()!=32 || spelling.size()!=32 || !std::ranges::is_permutation(order,signs)
            || !std::ranges::all_of(spelling,uppercase) || std::popcount(letters(spelling))>23)
            throw std::invalid_argument("Invalid route or spelling");
        std::array<char,128> key{};
        std::array<std::string,26> cycle;
        for (size_t i=0; i<order.size(); ++i) {
            char s=order[i],letter=spelling[i];
            if (char previous=key.at(s); previous && previous!=letter)
                throw std::invalid_argument("Inconsistent reading");
            if (!key[s]) cycle[letter-'A']+=s;
            key[s]=letter;
        }
        for (auto& group:cycle)
            if (group.size()>1 && !rotations_fit(group,"",order)) return false;
        eligible|=bit;
        for (int i:positions::singleton()) {
            char a=signs[i],u=key[a];
            auto& group=cycle[u-'A'];
            char successor=group[(group.find(a)+1)%group.size()];
            for (int j:positions::singleton()) {
                if (u==key[signs[j]]) equal[i][j]|=bit;
                if (signs[j]==successor) next[i][j]|=bit;
            }
        }
        return true;
    }

    Bits compatible(Sites const& p,Path const& path,Bits live) const {
        live&=eligible;
        for (int i=0;i<6 && live;++i) {
            auto a=p[path[i]];
            Bits follow=live;
            for (int j=i+1;j<7 && follow;++j) {
                auto b=p[path[j]];
                auto same=follow & equal[a][b];
                live&=~(same & ~next[a][b]);
                follow&=~same;
            }
        }
        return live;
    }
};

struct Cases {
    Cycles reading, ink;
    std::vector<std::string> orders,words;
    std::vector<uint64_t> byWord,byRoute;
    std::set<std::pair<std::string,std::string>> seen;

    static uint64_t flag(std::vector<std::string>& values,std::string const& text) {
        auto i=std::ranges::find(values,text)-values.begin();
        if (i>=64) throw std::length_error("Group overflow");
        if (i==static_cast<int>(values.size())) values.push_back(text);
        return uint64_t(1)<<i;
    }

    void add(std::string const& order,std::string const& text,View printed) {
        if (seen.size()>=128) throw std::length_error("Too many candidates");
        Bits bit=Bits(1)<<seen.size();
        if (!reading.add(order,text,bit)) return;
        if (!seen.emplace(order,text).second) throw std::invalid_argument("Duplicate candidate");
        for (size_t i=0;i<order.size();++i)
            if (text[i]!=printed.at(signs.find(order[i]))) throw std::invalid_argument("Key mismatch");
        ink.add(signs,printed,bit);
        byWord.push_back(flag(words,text));
        byRoute.push_back(flag(orders,order));
    }

    std::array<Bits,4> outcomes(Sites const& p) const {
        auto a=reading.compatible(p,original,reading.eligible);
        auto b=reading.compatible(p,folded,reading.eligible);
        return {a,b,a&b,ink.compatible(p,original,a&b)};
    }
};

template<class F>
void each(Bits active,F&& visit) {
    for (int offset=0;offset<128;offset+=64)
        for (uint64_t bits=static_cast<uint64_t>(active>>offset);bits;bits&=bits-1)
            visit(offset+std::countr_zero(bits));
}
}
