#pragma once

#include "score.hpp"
#include <bit>

namespace turns {
inline unsigned shortest(Cycle const& cycle) {
    const unsigned n=cycle.signs.size();
    if (n<=1 || cycle.steps.empty()) return 0;
    if (n>10) throw std::invalid_argument("Projection has too many signs");
    std::array<unsigned,128> id{};
    for (unsigned i=0;i<n;++i) id[cycle.signs[i]]=i;
    int net[10]{};
    unsigned backwards[10][10]{};
    for (auto [from,to]:cycle.steps) {
        auto i=id[from],j=id[to];
        ++net[j];
        --net[i];
        ++backwards[i][j];
    }
    int dp[1024];
    unsigned full=(1u<<n)-1;
    std::fill(dp,dp+full+1,1000000);
    dp[1]=int(n*backwards[0][0]);
    for (unsigned set=1;set<full;set+=2) {
        int position=std::popcount(set);
        for (unsigned left=full^set;left;left&=left-1) {
            unsigned a=std::countr_zero(left);
            unsigned next=set|(1u<<a);
            int add=position*net[a];
            for (unsigned previous=next;previous;previous&=previous-1)
                add+=int(n*backwards[a][std::countr_zero(previous)]);
            dp[next]=std::min(dp[next],dp[set]+add);
        }
    }
    int cost=dp[full]-int(cycle.steps.size());
    if (cost<0) throw std::logic_error("Negative cycle distance");
    return static_cast<unsigned>(cost);
}

struct alignas(64) Lanes {
    std::array<uint8_t,448> cells{};

    void add(Lanes const& other) {
        for (size_t i=0;i<cells.size();++i) cells[i]+=other.cells[i];
    }
};

inline constexpr std::string_view unitLetters="RADINSCHE";

class Plane {
    std::array<unsigned,26> type{};
    std::array<unsigned,128> bit{};
    std::array<char,8> signs{};
    std::array<std::array<Lanes,256>,9> unit{};
    std::array<uint8_t,256> other{};
    std::vector<Key> placements;
    std::string x,y;

    Cycle selected(Key const& assignment) const {
        Cycle result;
        for (auto const* s:{&x,&y}) {
            char last=0;
            for (char c:*s) if (assignment[c]) {
                result.add(c,last);
                last=c;
            }
        }
        return result;
    }

    uint8_t score(unsigned subset, char letter,Key const& pins) const {
        Key key{};
        for (char c:signs) {
            if (pins[c] && (pins[c]==letter)!=bool(subset&bit[c])) return 16;
            if (subset&bit[c]) key[c]=1;
        }
        for (char c:y) if (pins[c]==letter) key[c]=1;
        return static_cast<uint8_t>(std::min(6u,shortest(selected(key))));
    }

public:
    explicit Plane(std::string shortText,std::string longText) : x(std::move(shortText)),y(std::move(longText)) {
        unsigned seen=0;
        for (char c:x) if (!bit[c]) {
            signs.at(seen)=c;
            bit[c]=1u<<seen++;
        }
        if (seen!=8 || x.size()!=13 || y.size()!=32) throw std::invalid_argument("Wrong cipher shape");
        type.fill(9);
        for (unsigned j=0;j<unitLetters.size();++j) type[unitLetters[j]-'A']=j;
        for (unsigned r=0;r+7<=32;++r) for (unsigned i=0;i+6<=32;++i) {
            Key p{};
            if ((r+7<=i || i+6<=r) && assign(p,y.substr(r,7),"RADIANS") && assign(p,y.substr(i,6),"INCHES"))
                placements.push_back(p);
        }
        if (placements.empty() || placements.size()>448) throw std::invalid_argument("Unexpected placement count");
        #pragma omp parallel for schedule(dynamic)
        for (unsigned mask=0;mask<256;++mask) {
            other[mask]=score(mask,'B',{});
            for (size_t j=0;j<unitLetters.size();++j) {
                auto& values=unit[j][mask].cells;
                values.fill(16);
                for (size_t i=0;i<placements.size();++i) values[i]=score(mask,unitLetters[j],placements[i]);
            }
        }
    }

    unsigned minimum(Key const& shortKey, unsigned limit=6) const {
        std::array<uint8_t,26> mask{};
        for (char c:signs) mask[shortKey[c]-'A']|=bit[c];
        Lanes sum;
        unsigned scalar=0;
        for (unsigned j=0;j<26;++j) {
            if (type[j]<9) sum.add(unit[type[j]][mask[j]]);
            else scalar+=other[mask[j]];
        }
        auto m=*std::min_element(sum.cells.begin(),sum.cells.end());
        if (limit<6 && scalar+m>limit) return limit+1;
        if (m>=16) {
            bool legal=false;
            for (auto const& p:placements)
                if (std::ranges::all_of(signs,[&](char c){return !p[c] || p[c]==shortKey[c];})) {
                    legal=true;
                    break;
                }
            if (!legal) return 7;
        }
        return std::min(6u,scalar+m);
    }
};
}
