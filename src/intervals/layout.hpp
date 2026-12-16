#pragma once

#include "../pattern.hpp"
#include <array>
#include <bit>
#include <cstdint>

namespace intervals {
using Bits = uint32_t;
using Triple = std::array<Bits,3>;

struct Layout {
    Triple pairs{};
    Bits triple{};

    static Layout read(std::string_view s) {
        if (s.size()!=13 && s.size()!=32) throw std::invalid_argument("Expected a short cipher");
        Layout out;
        std::array<Bits,256> positions{};
        for (unsigned i = 0; i<s.size(); ++i) positions[static_cast<unsigned char>(s[i])] |= Bits(1)<<i;
        unsigned count = 0;
        for (Bits a : positions) {
            switch (std::popcount(a)) {
                case 0: case 1: break;
                case 2: out.pairs.at(count++) = a; break;
                case 3:
                    if (out.triple) throw std::invalid_argument("Additional triple");
                    out.triple = a;
                    break;
                default: throw std::invalid_argument("Unsupported multiplicity");
            }
        }
        if (count!=3 || (s.size()==13)!=(out.triple!=0)) throw std::invalid_argument("Unexpected multiplicities");
        std::ranges::sort(out.pairs,{},[](Bits a){return std::countr_zero(a);});
        return out;
    }
};

template<unsigned i, class Visit>
void addPairs(Bits rest, Layout& item, Visit& visit) {
    for (; std::popcount(rest)>=2*int(3-i); rest &= rest-1) {
        Bits first = rest&-rest;
        for (Bits right = rest^first; right; right &= right-1) {
            item.pairs[i] = first | (right&-right);
            if constexpr (i==2) visit(std::as_const(item));
            else addPairs<i+1>(rest^item.pairs[i],item,visit);
        }
    }
}

template<class Visit>
void enumerate(unsigned n, Visit visit) {
    Layout item;
    if (n==32) addPairs<0>(UINT32_MAX,item,visit);
    else if (n==13) {
        for (Bits a = 1; a<1u<<11; a <<= 1)
        for (Bits b = a<<1; b<1u<<12; b <<= 1)
        for (Bits c = b<<1; c<1u<<13; c <<= 1) {
            item.triple = a|b|c;
            addPairs<0>(8191u^item.triple,item,visit);
        }
    } else throw std::invalid_argument("Unsupported layout width");
}

enum Feature : unsigned { regular=1, extreme=2, mean=4, common=8, actual=16, tests=32 };

struct Facts {
    unsigned width, first = 0, last = 31, total = 0, maximum = 0, order = 0, flags = 0;
    explicit Facts(Layout const& item) : width(item.triple?13:32) {
        std::array<unsigned,3> finish{};
        auto include = [&](Bits m) {
            unsigned a = std::countr_zero(m), b = 31-std::countl_zero(m);
            first = std::max(first,a);
            last = std::min(last,b);
            total += b-a;
            return b-a;
        };
        for (unsigned j = 0; j<3; ++j) {
            maximum = std::max(maximum,include(item.pairs[j]));
            finish[j] = 31-std::countl_zero(item.pairs[j]);
            for (unsigned k = 0; k<j; ++k) {
                order <<= 1;
                order |= finish[k]>finish[j];
            }
        }
        if (Bits t = item.triple) {
            unsigned d = include(t);
            if (d==2*unsigned(std::countr_zero(t&(t-1))-std::countr_zero(t))) flags |= regular;
        } else flags |= regular;
        if (maximum+2>=width) flags |= extreme;
        if (2*total >= (width+1)*(width==13?4:3)) flags |= mean;
        if (first<last) flags |= common;
        if (total >= (width==13?28:63)) flags |= actual;
    }
};

struct Counts {
    std::array<uint64_t,tests> all{};
    std::array<std::array<uint64_t,8>,tests> ways{};
    void add(Facts const& facts) {
        for (unsigned t = facts.flags;; t = (t-1)&facts.flags) {
            ++all[t];
            ++ways[t][facts.order];
            if (!t) break;
        }
    }
};
}
