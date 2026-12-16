#pragma once

#include "links.hpp"

namespace emission {
struct Ranking {
    std::vector<unsigned> labels;
    Ranking(Observation const& data,std::string_view shared) {
        if (shared.size()!=5) throw std::invalid_argument("Expected five links");
        for (auto c:shared) {
            auto ix=data.labels.find(c);
            if (ix==data.labels.npos || std::count(shared.begin(),shared.end(),c)!=1)
                throw std::invalid_argument("Bad link");
            labels.push_back(ix);
        }
        for (unsigned i=0;i<data.labels.size();++i)
            if (shared.find(data.labels[i])==shared.npos) labels.push_back(i);
    }

    std::array<uint8_t,maxCells> positions(State const& s,Wheels const& w,WheelDraw& draw,Stream& rng,
                                           bool integrated) const {
        std::array<uint8_t,maxCells> symbols{};
        std::array<uint8_t,26> first{};
        std::array<Slots,26> slots;
        std::array<bool,26> sampled{};
        for (unsigned j=0;j<labels.size();++j) {
            unsigned c=s.key[labels[j]]/width,ordinal=s.key[labels[j]]%width;
            unsigned d=0;
            if (!first[c]) first[c]=ordinal+1;
            else if (!integrated) {
                if (!sampled[c]) {
                    slots[c]=draw.position(w,s.nodes[c],rng.unit());
                    sampled[c]=true;
                }
                auto m=w[s.nodes[c]].size;
                d=(m+slots[c][ordinal]-slots[c][first[c]-1])%m;
            }
            symbols[j]=c*width+d;
        }
        return symbols;
    }
};

struct Residual {
    uint8_t letter,anchors,privateSlots;
    auto operator<=>(Residual const&) const=default;
};

struct ShortShape {
    uint64_t common{};
    std::array<Residual,8> other{};
    unsigned count{};
    auto operator<=>(ShortShape const&) const=default;
};

struct ShortDraw {
    ShortShape shape;
    double weight;
};

struct LongDraw {
    uint64_t common;
    std::array<uint8_t,26> used{};
    double weight;
};

inline uint64_t signature(std::array<uint8_t,maxCells> const& key) {
    Projection codes{};
    std::copy_n(key.begin(),5,codes.begin());
    return pack(codes);
}

inline ShortDraw shortDraw(std::array<uint8_t,maxCells> const& key,unsigned n,Counts const& cap,
                           double weight,bool integrated) {
    if (n<5 || n>13) throw std::invalid_argument("Invalid short alphabet");
    ShortDraw local{{signature(key)},weight};
    std::array<uint8_t,26> occupied{},anchors{};
    for (unsigned j=0;j<5;++j) {
        unsigned c=key[j]/width;
        if (integrated) local.weight/=cap[c]-anchors[c];
        else if (!anchors[c]) local.weight/=cap[c];
        ++anchors[c];
    }
    for (unsigned j=5;j<n;++j) {
        unsigned c=key[j]/width;
        if (integrated) ++occupied[c];
        else occupied[c]|=1u<<(key[j]%width);
    }
    for (unsigned c=0;c<26;++c) if (occupied[c])
        local.shape.other[local.shape.count++]={uint8_t(c),anchors[c],occupied[c]};
    return local;
}

inline LongDraw longDraw(std::array<uint8_t,maxCells> const& key,unsigned n,double weight,bool integrated) {
    LongDraw local{signature(key),{},weight};
    for (unsigned j=0;j<n;++j) {
        unsigned c=key[j]/width;
        if (integrated) ++local.used[c];
        else local.used[c]|=1u<<(key[j]%width);
    }
    return local;
}

inline unsigned available(unsigned size,unsigned used,unsigned blocked) {
    unsigned choices=0;
    for (unsigned d=0;d<size;++d) {
        unsigned shifted=((used<<d)|(used>>(size-d)))&((1u<<size)-1);
        choices+=!(shifted&blocked);
    }
    return choices;
}

inline double allowance(ShortShape const& x,LongDraw const& y,Counts const& cap,bool integrated) {
    double p=1;
    for (unsigned i=0;i<x.count;++i) {
        auto const& [a,fixed,used]=x.other[i];
        unsigned blocked=y.used[a],m=cap[a];
        if (!blocked) continue;
        if (integrated) {
            if (blocked+used>m) return 0;
            for (unsigned j=0;j<used;++j) p*=double(m-blocked-j)/(m-fixed-j);
        } else if (fixed) {
            if (blocked&used) return 0;
        } else if (std::has_single_bit(used)) {
            p*=double(m-std::popcount(blocked))/m;
        } else {
            p*=double(available(m,used,blocked))/m;
        }
    }
    return p;
}

inline void compress(std::vector<ShortDraw>& draws) {
    std::sort(draws.begin(),draws.end(),[](auto const& x,auto const& y){return x.shape<y.shape;});
    size_t cursor=0;
    for (auto const& item:draws) {
        if (cursor && draws[cursor-1].shape==item.shape) draws[cursor-1].weight+=item.weight;
        else draws[cursor++]=item;
    }
    draws.resize(cursor);
}

inline double permutations(unsigned n,unsigned r) {
    if (n<r) return 0;
    double p=1;
    for (unsigned j=0;j<r;++j) p*=n-j;
    return p;
}

struct Equality {
    unsigned long long hits{};
    double x{},y{},positive{},exact{};
    double weight() const {return x*y;}
};

inline Equality intersect(std::vector<ShortDraw>& a,std::vector<LongDraw>& b,Counts const& cap,
                          unsigned u,unsigned v,double px,double py,bool integrated) {
    compress(a);
    std::sort(b.begin(),b.end(),[](auto const& x,auto const& y){return x.common<y.common;});
    Equality out{0,px,py,0,0};
    size_t lo=0;
    for (auto const& y:b) {
        while (lo<a.size() && a[lo].shape.common<y.common) ++lo;
        for (size_t j=lo;j<a.size() && a[j].shape.common==y.common;++j) {
            ++out.hits;
            double p=a[j].weight*y.weight;
            out.positive+=p;
            out.exact+=p*allowance(a[j].shape,y,cap,integrated);
        }
    }
    unsigned m=std::accumulate(cap.begin(),cap.end(),0u);
    if (u<5 || v<5 || m<u+v-5) throw std::invalid_argument("Insufficient alphabet for this pair");
    out.positive*=permutations(m,5);
    out.exact*=permutations(m,u)/permutations(m-v,u-5);
    return out;
}
}
