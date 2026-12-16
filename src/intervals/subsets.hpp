#pragma once

#include "layout.hpp"
#include <gmpxx.h>
#include <random>

namespace intervals {

enum class Window { interleaved, halves };
using Histogram = std::array<unsigned,7>;
constexpr Histogram observed{1,1,1,21,3,3,2};
constexpr std::array<unsigned,8> count13{1,2,3,0,0,1,2,0};
constexpr std::array<unsigned,8> count32{0,0,0,1,2,1,1,0};

inline int role(unsigned a, unsigned b) {
    for (unsigned i=0; i<count13.size(); ++i)
        if (count13[i]==a && count32[i]==b) return i;
    return -1;
}

using Cell = uint16_t;
using Random = std::mt19937_64;

struct Positions {
    std::vector<Cell> left, right;
    unsigned choices(unsigned action, Window w) const {
        auto ways = [](unsigned n, unsigned k) {
            if (n<k) return 0u;
            unsigned product = 1;
            for (unsigned i=0; i<k; ++i) product = product*(n-i)/(i+1);
            return product;
        };
        auto a=count13[action], b=count32[action];
        if (a>left.size()) return 0;
        return ways(left.size(),a)*ways(w==Window::halves ? right.size() : left.size()-a,b);
    }
};

struct Portion {
    std::array<Cell,3> locations{};
    unsigned kind{};
};

inline Portion select(const Positions& pool, Window w, unsigned kind, Random& gen) {
    Portion out{{},kind};
    unsigned a = count13[kind], n = a+count32[kind];
    for (unsigned i=0; i<n; ++i) {
        auto& group = w==Window::halves && i>=a ? pool.right : pool.left;
        std::uniform_int_distribution<unsigned> pick(0,group.size()-1);
        auto end = out.locations.begin()+i;
        Cell t;
        do t = group[pick(gen)]; while (std::find(out.locations.begin(),end,t)!=end);
        *end=t;
    }
    return out;
}

struct Probability {
    mpz_class weight;
    std::array<uint64_t,7> cut{};
};

class Sampler {
    Window window;
    std::vector<Positions> pool;
    Histogram radix, stride;
    unsigned extent;
    std::vector<Probability> table;
    std::vector<std::array<unsigned,8>> multiplicity;

    const Probability& at(unsigned index, unsigned key) const {
        return table[index*extent+key];
    }

    mpz_class weight(unsigned index, unsigned key, unsigned action) const {
        if (action==7) return at(index+1,key).weight;
        if (key/stride[action]%radix[action]==0) return 0;
        return multiplicity[index][action]*at(index+1,key-stride[action]).weight;
    }

    void add(unsigned index, unsigned key) {
        auto& cell = table[index*extent+key];
        std::array<mpz_class,7> sums;
        for (unsigned i=0; i<7; ++i) {
            cell.weight += weight(index,key,i);
            sums[i] = cell.weight;
        }
        cell.weight += weight(index,key,7);
        if (cell.weight==0) return;
        for (unsigned i=0; i<7; ++i) {
            sums[i] <<= 64;
            sums[i] /= cell.weight;
            cell.cut[i] = mpz_fits_ulong_p(sums[i].get_mpz_t()) ? sums[i].get_ui() : UINT64_MAX;
        }
    }

    unsigned boundary(unsigned index, unsigned key, uint64_t prefix, Random& gen) const {
        mpz_class lo = prefix, denominator = mpz_class(1)<<64;
        const auto& total = at(index,key).weight;
        while (true) {
            mpz_class cumulative = 0;
            for (unsigned i=0; i<8; ++i) {
                cumulative += weight(index,key,i);
                if ((lo+1)*total <= cumulative*denominator) return i;
                if (lo*total < cumulative*denominator) break;
            }
            lo = (lo<<64)+gen();
            denominator <<= 64;
        }
    }

public:
    Sampler(std::string_view s, Window w, Histogram demand=observed) : window(w), extent(1) {
        static_assert(sizeof(unsigned long)==8);
        if (s.size()>408) throw std::invalid_argument("Archive too long");
        std::array<Positions,256> bySign;
        for (Cell i=0; i<s.size(); ++i) {
            auto& p=bySign[static_cast<unsigned char>(s[i])];
            (w==Window::halves && i>=s.size()/2 ? p.right : p.left).push_back(i);
        }
        for (auto& p:bySign) {
            if (p.left.empty() && p.right.empty()) continue;
            auto& row=multiplicity.emplace_back();
            for (unsigned i=0; i<8; ++i) row[i]=p.choices(i,w);
            pool.push_back(std::move(p));
        }
        for (unsigned i=0; i<7; ++i) {
            if (demand[i]>observed[i]) throw std::invalid_argument("Demand too large");
            stride[i]=extent;
            radix[i]=demand[i]+1;
            extent*=radix[i];
        }
        table.resize((pool.size()+1)*extent);
        table[pool.size()*extent].weight=1;
        for (unsigned i=pool.size(); i-->0;)
            for (unsigned k=0; k<extent; ++k) add(i,k);
    }

    const mpz_class& total() const { return at(0,extent-1).weight; }

    template<class Accept>
    void draw(Random& gen, Accept accept) const {
        if (total()==0) throw std::domain_error("Empty stratum");
        unsigned k=extent-1;
        for (unsigned j=0; k; ++j) {
            auto& cut=at(j,k).cut;
            uint64_t sample=gen();
            unsigned i=std::lower_bound(cut.begin(),cut.end(),sample)-cut.begin();
            if (i<7 && cut[i]==sample) i=boundary(j,k,sample,gen);
            if (i==7) continue;
            k-=stride[i];
            accept(select(pool[j],window,i,gen));
        }
    }
};
}
