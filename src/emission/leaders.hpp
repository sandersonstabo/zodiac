#pragma once

#include "marginal.hpp"
#include <bit>

namespace emission::leaders {
struct Entry {
    std::string text;
    double mass;
};

struct Better {
    bool operator()(Entry const& a,Entry const& b) const {
        return a.mass>b.mass || (a.mass==b.mass && a.text<b.text);
    }
};

class Best {
    size_t limit;
    std::vector<Entry> heap;
public:
    explicit Best(size_t n):limit(n) {
        if (!limit) throw std::invalid_argument("Empty leaderboard");
        heap.reserve(limit);
    }

    double minimum() const { return heap.size()<limit?0:heap.front().mass; }

    void add(Entry row) {
        if (heap.size()==limit) {
            if (!Better{}(row,heap.front())) return;
            std::pop_heap(heap.begin(),heap.end(),Better{});
            heap.pop_back();
        }
        heap.push_back(std::move(row));
        std::push_heap(heap.begin(),heap.end(),Better{});
    }

    void merge(Best& other) {
        for (auto& row:other.heap) add(std::move(row));
        other.heap.clear();
    }

    std::vector<Entry> finish() {
        std::sort_heap(heap.begin(),heap.end(),Better{});
        return std::move(heap);
    }
};

inline std::string text(Factorization const& model,Assignment key,unsigned second,unsigned hook) {
    key[6]=second;
    key[7]=hook;
    std::string value;
    for (char s:model.signs) value+=char('A'+key.at(model.alphabet.find(s)));
    return value;
}

inline std::string opening(unsigned base,unsigned index) {
    std::string value(5,'A');
    for (unsigned j:{1u,4u,3u,2u,0u}) {
        value[j]+=index%base;
        index/=base;
    }
    return value;
}

inline void complete(Best& best,double* starts,Assignment const& key,unsigned available,Prior const& f,
                     Factorization const& model) {
    auto const& e=f.variable[0];
    auto const& h=f.variable[1];
    double total=0,largest=0,maximum=0;
    for (unsigned bits=available;bits;bits&=bits-1) {
        auto i=std::countr_zero(bits);
        total+=h[i];
        largest=std::max(largest,e[i]);
        maximum=std::max(maximum,h[i]);
    }
    for (unsigned bits=available;bits;bits&=bits-1) {
        auto i=std::countr_zero(bits);
        starts[i]+=f.scale*e[i]*(total-h[i]);
    }
    if (f.scale*largest*maximum<best.minimum()) return;
    for (unsigned bits=available;bits;bits&=bits-1) {
        auto i=std::countr_zero(bits);
        auto score=f.scale*e[i];
        if (score*maximum<best.minimum()) continue;
        for (unsigned rest=available^(1u<<i);rest;rest&=rest-1) {
            auto j=std::countr_zero(rest);
            double mass=score*h[j];
            if (mass>=best.minimum()) best.add({text(model,key,i,j),mass});
        }
    }
}

struct Result {
    std::vector<Entry> top;
    std::vector<double> starts;
    uint64_t count;
    double mass() const {
        return std::accumulate(starts.begin(),starts.end(),0.);
    }
};

inline Result find(Factorization const& f,unsigned size) {
    if (f.core!="ANz0MK" || f.loose!="E[" || f.base<8 || f.base>26)
        throw std::invalid_argument("Invalid set of free letters");
    Best best(size);
    unsigned b=f.base,mask=(1u<<b)-1;
    std::vector<double> prefixes(linkage::cells(b,5));
    uint64_t count=0;
    #pragma omp parallel reduction(+:count)
    {
        Best local(size);
        #pragma omp for schedule(dynamic,1)
        for (unsigned pair=0;pair<b*b;++pair) {
            unsigned a=pair/b,n=pair%b;
            if (a==n) continue;
            auto unassigned=mask^(1u<<a)^(1u<<n);
            for (unsigned z=0;z<b;++z) if (unassigned&(1u<<z))
                for (unsigned o=0;o<b;++o) if (o!=z && (unassigned&(1u<<o))) {
                    auto free=unassigned^(1u<<z)^(1u<<o);
                    auto cell=((pair*b+z)*b+o)*b;
                    for (unsigned m=0;m<b;++m) if (free&(1u<<m))
                        for (unsigned k=0;k<b;++k) if (m!=k && (free&(1u<<k))) {
                            Assignment key{a,n,z,o,m,k,0,0};
                            auto possible=free^(1u<<m)^(1u<<k);
                            complete(local,prefixes.data()+cell,key,possible,f.evaluate(key),f);
                            ++count;
                        }
                }
        }
        #pragma omp critical
        best.merge(local);
    }
    return {best.finish(),std::move(prefixes),count*(b-6)*(b-7)};
}
}
