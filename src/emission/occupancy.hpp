#pragma once

#include "wheel.hpp"
#include <unordered_map>

namespace emission {
struct Shape {
    std::array<double,9> distinct{};
    std::array<double,8> small{};

    void include(unsigned unique,unsigned pairs,unsigned triples,bool larger,double probability) {
        if (unique<distinct.size()) distinct[unique]+=probability;
        if (!larger && pairs<=3 && triples<=1) small[4*triples+pairs]+=probability;
    }

    Shape restricted(double q,unsigned times) const {
        Shape result=*this;
        for (auto& x:result.distinct) x*=1-q;
        for (auto& x:result.small) x*=1-q;
        result.include(1,times==2,times==3,times>3,q);
        return result;
    }

    Shape combine(Shape const& other) const {
        Shape result;
        for (unsigned i=0;i<distinct.size();++i) if (distinct[i])
            for (unsigned j=0;i+j<distinct.size();++j)
                result.distinct[i+j]+=distinct[i]*other.distinct[j];
        for (unsigned i=0;i<small.size();++i) if (small[i])
            for (unsigned j=0;i+j<small.size();++j)
                if (i%4+j%4<=3) result.small[i+j]+=small[i]*other.small[j];
        return result;
    }
};

using ShapeTable=std::array<Shape,14>;

inline ShapeTable occupations(unsigned m,double error) {
    if (!m || m>limit || !(error>=0 && error<=1)) throw std::invalid_argument("Invalid occupancy parameters");
    ShapeTable histograms{};
    constexpr unsigned shift=28;
    std::unordered_map<unsigned,double> current{{1,1}},next;
    for (unsigned t=1;t<=13;++t) {
        next.clear();
        for (auto const& [state,prob]:current) {
            unsigned seen=0,doubles=0,triples=0;
            bool large=false;
            for (unsigned j=0;j<m;++j) {
                unsigned n=(state>>(4*j))&15;
                seen+=n>0;
                doubles+=n==2;
                triples+=n==3;
                large|=n>3;
            }
            histograms[t].include(seen,doubles,triples,large,prob);
            if (t==13) continue;
            unsigned successor=((state>>shift)+1)%m;
            for (unsigned j=0;j<m;++j) {
                double p=error/m+(j==successor?1-error:0);
                unsigned digits=(state&((1u<<shift)-1))+(1u<<(4*j));
                if (p>0) next[digits|(j<<shift)]+=prob*p;
            }
        }
        current.swap(next);
    }
    return histograms;
}

struct CountsOfUses {
    std::array<uint8_t,26> times{};
    std::array<uint8_t,13> names{};
    unsigned size=0;

    void enter(unsigned a) {
        if (!times[a]) names[size++]=a;
        ++times[a];
    }

    uint64_t signature(Counts const& slots) const {
        std::array<uint8_t,6> codes{};
        unsigned n=0;
        for (unsigned i=0;i<size;++i) {
            unsigned a=names[i],t=times[a];
            if (t<2) continue;
            unsigned v=t*8+slots[a];
            unsigned j=n++;
            for (;j && codes[j-1]>v;--j) codes[j]=codes[j-1];
            codes[j]=v;
        }
        uint64_t key=0;
        for (unsigned i=0;i<n;++i) key=128*key+codes[i];
        return key;
    }
};

struct ShapeRates {
    double eight{},profile{};
    void contribute(ShapeRates x,double w) {
        eight+=w*x.eight;
        profile+=w*x.profile;
    }
};

struct Occupancy {
    std::array<ShapeTable,limit+1> bySize{};
    explicit Occupancy(double e) {
        for (unsigned j=1;j<=limit;++j) bySize[j]=occupations(j,e);
    }

    ShapeRates evaluate(uint64_t signature,double q) const {
        unsigned singles=13;
        Shape combined;
        combined.include(0,0,0,false,1);
        while (signature) {
            auto t=unsigned(signature%128)/8,m=unsigned(signature%8);
            if (!m || t<2 || t>singles) throw std::invalid_argument("Invalid multiplicity signature");
            combined=combined.combine(bySize[m][t].restricted(q,t));
            singles-=t;
            signature/=128;
        }
        return {singles<=8?combined.distinct[8-singles]:0,combined.small[7]};
    }
};
}
