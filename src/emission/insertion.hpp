#pragma once

#include "sequence.hpp"
#include <bit>

namespace emission {
struct Partial {
    std::array<uint32_t,26> masks{};
    std::array<uint8_t,maxCells> key{};
    unsigned context{};
    uint32_t repeats{};
};

class Insertion {
    struct Cached {
        uint64_t label{};
        double value{};
    };
    Kernel const& kernel;
    Sequence const& order;
    Wheels& wheels;
    std::array<std::array<double,33>,width> distinct{};
    std::vector<Cached> cache;

    double evaluate(unsigned size,uint32_t mask) {
        std::array<uint8_t,maxCells> ordinal{};
        uint32_t state=wheels.root(size);
        double p=1;
        while (mask) {
            unsigned index=std::countr_zero(mask);
            mask&=mask-1;
            auto id=order.order[index].id;
            if (!ordinal[id]) {
                if (wheels[state].seen==size) return 0;
                ordinal[id]=wheels[state].seen+1;
            }
            unsigned c=ordinal[id]-1;
            p*=wheels[state].chance[c];
            state=wheels.step(state,c);
        }
        return p;
    }

public:
    Insertion(Kernel const& k,Sequence const& seq,Wheels& w)
        :kernel(k),order(seq),wheels(w),cache(1u<<15) {
        if (order.boundary!=order.order.size() || order.boundary>32)
            throw std::invalid_argument("Expected one message of at most 32 signs");
        for (unsigned m=1;m<=limit;++m) {
            uint32_t id=wheels.root(m);
            for (unsigned j=0;j<m;++j) {
                distinct[m][j]=wheels[id].fresh;
                id=wheels.step(id,j);
            }
        }
    }

    double score(unsigned size,uint32_t mask) {
        uint64_t code=(uint64_t(size)<<32)|mask;
        auto& e=cache[(code*0x9e3779b97f4a7c15ULL)>>(64-15)];
        if (code!=e.label) e={code,evaluate(size,mask)};
        return e.value;
    }

    double increment(const Partial& s,unsigned a,unsigned pos) {
        unsigned m=kernel.sizes[a];
        uint32_t mask=s.masks[a];
        return score(m,mask|(1u<<order.placement[pos]))/score(m,mask);
    }

    double proposal(Partial const& s,Cell cell,unsigned pos,double* weights) {
        auto const p=kernel.model.probabilities[std::min(kernel.span,pos+1)].data()+s.context*kernel.base;
        if (!cell.first) {
            unsigned a=s.key[cell.id]/width;
            return weights[a]=p[a]*increment(s,a,pos);
        }
        for (unsigned c=0;c<kernel.base;++c) {
            unsigned used=std::popcount(s.masks[c]);
            weights[c]=p[c]*distinct[kernel.sizes[c]][used];
        }
        uint32_t repeats=s.repeats;
        while (repeats) {
            unsigned a=std::countr_zero(repeats);
            repeats&=repeats-1;
            weights[a]=p[a]*increment(s,a,pos);
        }
        double sum=0;
        for (unsigned c=0;c<kernel.base;++c) sum+=weights[c];
        return sum;
    }

    void record(Partial& s,Cell cell,unsigned pos,unsigned a) const {
        if (cell.first) s.key[cell.id]=a*width;
        else s.repeats|=1u<<a;
        s.masks[a]|=1u<<order.placement[pos];
        s.context=(s.context*kernel.base+a)%kernel.modulus;
    }

    double advance(Partial& s,Cell cell,unsigned pos,Stream& rng) {
        double weights[26];
        double total=proposal(s,cell,pos,weights);
        if (!(total>0)) throw std::runtime_error("No legal symbol assignment");
        unsigned a=s.key[cell.id]/width;
        if (cell.first) {
            auto u=total*rng.unit();
            for (unsigned c=0;c<kernel.base;++c) {
                if (weights[c]>0) a=c;
                u-=weights[c];
                if (u<0) break;
            }
        }
        record(s,cell,pos,a);
        return total;
    }

    template<class Project>
    EstimatePair run(Population<Partial>& particles,Observation const& data,uint64_t seed,Project const& project) {
        if (data.boundary!=order.boundary || data.boundary!=data.path.size())
            throw std::invalid_argument("Observation and page sizes differ");
        return particles.sample(Partial{},data,seed,
            [&](Partial& s,Cell cell,unsigned pos,Stream& rng){ return advance(s,cell,pos,rng); },
            [](Partial&){ throw std::logic_error("Unexpected message boundary"); },
            [&](Partial const& s,double p){
                State trace(wheels,kernel.sizes,kernel.base);
                order.restore(s.key,trace,wheels,kernel);
                trace.context=s.context;
                project(trace,p);
            });
    }
};
}
