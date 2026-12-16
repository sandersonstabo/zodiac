#pragma once

#include "subsets.hpp"
#include <bitset>

namespace intervals {

struct Arrangement {
    Layout small, large;
    std::array<unsigned,5> shared;
    void order() {
        auto position = [](Bits p) { return std::countr_zero(p); };
        std::ranges::sort(small.pairs,{},position);
        std::ranges::sort(large.pairs,{},position);
    }
};

inline Arrangement recorded(std::string_view a, std::string_view b) {
    Arrangement out{Layout::read(a),Layout::read(b),{}};
    Histogram counts{};
    unsigned n=0;
    std::array<std::array<unsigned,2>,256> seen{};
    for (unsigned char c:a) ++seen[c][0];
    for (unsigned char c:b) ++seen[c][1];
    for (auto [x,y]:seen) {
        int r=role(x,y);
        if (r<0) throw std::invalid_argument("Invalid joint role");
        if (r!=7) ++counts[r];
    }
    if (counts!=observed) throw std::invalid_argument("Wrong joint profile");
    for (unsigned j=0; j<b.size(); ++j)
        if (seen[static_cast<unsigned char>(b[j])][0]) out.shared[n++]=j;
    return out;
}

struct Selection {
    std::array<Cell,13> left{};
    std::array<Cell,32> right{};
    unsigned p=0, q=0, x=0, y=0, z=0;

    void add(Portion part) {
        auto [cells,k]=part;
        if (k==1 || k==6) {
            left[p++]=cells[0];
            left[p++]=cells[1];
        } else if (k==2) std::copy_n(cells.begin(),3,left.begin()+6);
        else if (k==0 || k==5) left[9+x++]=cells[0];
        if (k==4) {
            right[q++]=cells[0];
            right[q++]=cells[1];
        } else if (k==5 || k==6) right[6+y++]=cells[count13[k]];
        else if (k==3) right[11+z++]=cells[0];
    }
};

using Route = std::array<Cell,408>;

template<size_t N, size_t Used>
inline auto ranks(const std::array<Cell,N>& data, const Route& route) {
    std::array<uint64_t,7> sets{};
    std::array<unsigned,7> prefix{};
    std::array<unsigned,Used> result{};
    for (Cell c:data) {
        unsigned b=route[c];
        sets[b>>6] |= uint64_t(1)<<(b&63u);
    }
    for (unsigned j=1; j<7; ++j) prefix[j]=prefix[j-1]+std::popcount(sets[j-1]);
    for (unsigned j=0; j<Used; ++j) {
        unsigned b=route[data[j]];
        result[j]=prefix[b>>6]+std::popcount(sets[b>>6]&((uint64_t(1)<<(b&63u))-1));
    }
    return result;
}

inline Arrangement make(const std::array<unsigned,9>& a, const std::array<unsigned,11>& b) {
    auto bit=[](unsigned p){return Bits(1)<<p;};
    Arrangement out;
    for (unsigned j=0; j<3; ++j) {
        out.small.pairs[j]=bit(a[j*2])|bit(a[j*2+1]);
        out.large.pairs[j]=bit(b[j*2])|bit(b[j*2+1]);
        out.small.triple|=bit(a[j+6]);
    }
    std::copy_n(b.begin()+6,5,out.shared.begin());
    out.order();
    return out;
}

inline Arrangement arranged(const Selection& s, const Route& route) {
    return make(ranks<13,9>(s.left,route),ranks<32,11>(s.right,route));
}

template<unsigned N, unsigned Used>
inline auto places(Random& gen) {
    std::array<unsigned,N> values;
    std::array<unsigned,Used> result;
    for (unsigned i=0; i<N; ++i) values[i]=i;
    for (unsigned i=0; i<Used; ++i) {
        unsigned j=std::uniform_int_distribution<unsigned>(0,N-i-1)(gen);
        result[i]=values[j];
        values[j]=values[N-i-1];
    }
    return result;
}

inline Arrangement shuffled(Random& gen) {
    auto a=places<13,9>(gen);
    return make(a,places<32,11>(gen));
}

template<class F>
inline void placements(unsigned a, unsigned b, F f) {
    unsigned k=0;
    for (unsigned i=0; i+a<=32; ++i)
    for (unsigned j=0; j+b<=32; ++j)
        if (i+a<=j || j+b<=i) f(k++,i,j);
}

struct Freedom {
    using Units = std::bitset<420>;
    using Blocks = std::bitset<210>;
    std::array<Units,32> hit{};
    std::array<std::array<Units,32>,32> conflict{};
    std::array<Blocks,32> cover{};

    Freedom() {
        placements(7,6,[&](unsigned i, unsigned r, unsigned s){
            std::string message(32,' ');
            message.replace(r,7,"RADIANS");
            message.replace(s,6,"INCHES");
            for (unsigned a=0; a<32; ++a) if (message[a]!=' ') {
                hit[a].set(i);
                for (unsigned b=a+1; b<32; ++b)
                    if (message[b]!=' ' && message[a]!=message[b]) conflict[a][b].set(i);
            }
        });
        placements(10,9,[&](unsigned i, unsigned r, unsigned s){
            for (unsigned a=r; a<r+10; ++a) cover[a].set(i);
            for (unsigned a=s; a<s+9; ++a) cover[a].set(i);
        });
    }

    unsigned freeUnits(const Arrangement& x) const {
        Units forbidden;
        for (unsigned p:x.shared) forbidden|=hit[p];
        for (Bits pair:x.large.pairs) forbidden|=conflict[std::countr_zero(pair)][31-std::countl_zero(pair)];
        return 420-forbidden.count();
    }

    unsigned minimum(const Arrangement& x) const {
        Blocks one, two;
        for (unsigned p:x.shared) {
            two|=one&cover[p];
            one|=cover[p];
        }
        if (!one.all()) return 0;
        if (!two.all()) return 1;
        unsigned answer=5;
        for (unsigned i=0; i<210; ++i) {
            unsigned count=0;
            for (unsigned p:x.shared) count+=cover[p][i];
            if (count==2) return 2;
            answer=std::min(count,answer);
        }
        return answer;
    }
};
}
