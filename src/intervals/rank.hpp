#pragma once

#include "sets.hpp"

namespace intervals {

using Places = std::bitset<420>;
using FreedomScores = std::array<unsigned,8>;
using Marks = std::array<Places,32>;

struct Matches {
    Marks hit{};
    std::array<Places,8> valid{};

    explicit Matches(const Layout& layout) {
        placements(7,6,[&](unsigned p,unsigned a,unsigned b){
            for (unsigned x=a; x<a+7; ++x) hit[x].set(p);
            for (unsigned x=b; x<b+6; ++x) hit[x].set(p);
            for (unsigned j=0; j<4; ++j) {
                std::string r="RADIANS", i="INCHES";
                if (j&1) std::ranges::reverse(r);
                if (j&2) std::ranges::reverse(i);
                std::string msg(32,' ');
                msg.replace(a,7,r);
                msg.replace(b,6,i);
                unsigned edits=0;
                for (Bits pair:layout.pairs) {
                    char left=msg[std::countr_zero(pair)], right=msg[31-std::countl_zero(pair)];
                    edits+=left!=' ' && right!=' ' && left!=right;
                }
                valid[j][p]=edits==0;
                valid[j+4][p]=edits<=1;
            }
        });
    }

    FreedomScores score(const Sites& s) const {
        Places used;
        for (unsigned x:s) used|=hit[x];
        FreedomScores out{};
        for (unsigned j=0; j<8; ++j) out[j]=(valid[j]&~used).count();
        return out;
    }
};

struct Layers {
    Marks hit{};
    Places full{};
    Layers(unsigned a,unsigned b) {
        if (a<7 || b<6 || a+b>32) throw std::invalid_argument("Wrong block lengths");
        placements(a,b,[&](unsigned p,unsigned i,unsigned j){
            full.set(p);
            for (unsigned x=i; x<i+a; ++x) hit[x].set(p);
            for (unsigned x=j; x<j+b; ++x) hit[x].set(p);
        });
    }

    unsigned minimum(const Sites& s) const {
        std::array<Places,5> layers{};
        for (unsigned j=0; j<s.size(); ++j) {
            const auto& cell=hit[s[j]];
            for (unsigned k=j; k; --k) layers[k]|=layers[k-1]&cell;
            layers[0]|=cell;
        }
        for (unsigned k=0; k<5; ++k) if (layers[k]!=full) return k;
        return 5;
    }
};

enum class Pool { all, mixed, fixed, rows, narrow };

inline bool member(const Sites& s, std::string_view z, Pool pool) {
    if (pool==Pool::all) return true;
    unsigned capitals=0, row=0, low=17, high=0;
    bool hook=false, cross=false;
    for (unsigned j:s) {
        row+=j<17;
        capitals+=uppercase(z[j]);
        hook|=z[j]=='[';
        cross|=z[j]=='z';
        low=std::min(low,j%17);
        high=std::max(high,j%17);
    }
    if (pool==Pool::rows) return row==3;
    if (capitals!=3) return false;
    if (pool==Pool::mixed) return true;
    if (!hook || !cross) return false;
    return pool==Pool::fixed || high-low<5;
}

struct Point {
    unsigned m,f;
    bool atLeast(const Point& x) const {return m>=x.m && f>=x.f;}
    Point orient(unsigned dir) const {
        return {dir&1?5-m:m,dir&2?420-f:f};
    }
};

struct Rank {
    using Table = std::array<std::array<unsigned,421>,6>;
    Table counts{}, dominators{}, calibrated{};

    Rank(const std::vector<Point>& points, std::vector<unsigned>& distribution) {
        std::ranges::fill(distribution,0u);
        for (auto [m,f]:points) ++counts[m][f];
        for (int m=5; m>=0; --m) {
            unsigned tail=0;
            for (int f=420; f>=0; --f) {
                tail+=counts[m][f];
                unsigned d=tail+(m<5 ? dominators[m+1][f] : 0u);
                dominators[m][f]=d;
                distribution[d]+=counts[m][f];
            }
        }
        std::partial_sum(distribution.begin(),distribution.end(),distribution.begin());
        for (unsigned m=0; m<6; ++m) for (unsigned f=0; f<421; ++f)
            calibrated[m][f]=distribution[dominators[m][f]];
    }

    unsigned d(Point p) const { return dominators[p.m][p.f]; }
    unsigned r(Point p) const { return calibrated[p.m][p.f]; }
};

struct Trial {
    Sites sites;
    FreedomScores freedom;
    std::array<unsigned,36> touched;
};

struct Family {
    std::vector<unsigned> best;
    unsigned tests=0, leader=0, commonM=0, commonF=0, chosen=0;
    Family(size_t n, unsigned actual) : best(n,n+1), chosen(actual) {}

    void add(const Rank& r, const std::vector<Point>& v, unsigned key) {
        ++tests;
        if (r.r(v[chosen])<best[chosen]) {
            leader=key;
            commonM=v[chosen].m;
            commonF=v[chosen].f;
        }
        for (unsigned j=0; j<v.size(); ++j) best[j]=std::min(best[j],r.r(v[j]));
    }

    unsigned atMost(unsigned n) const {
        return std::ranges::count_if(best,[&](unsigned v){return v<=n;});
    }
};

}
