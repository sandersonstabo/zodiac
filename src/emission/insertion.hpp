#pragma once

#include "sequence.hpp"
#include <bit>

namespace emission {
struct Partial {
    std::array<uint64_t,26> masks{};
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
    std::array<std::array<std::array<double,maxCells+1>,width>,width> distinct{};
    std::vector<Cached> cache;

    double evaluate(unsigned size,uint64_t mask) {
        std::array<uint8_t,maxCells> ordinal{};
        uint32_t state=wheels.root(size);
        double p=1;
        bool second=false;
        while (mask) {
            unsigned index=std::countr_zero(mask);
            mask&=mask-1;
            if (!second && index>=order.boundary) {
                state=wheels.restart(state);
                second=true;
            }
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
        for (unsigned m=1;m<=limit;++m) {
            uint32_t id=wheels.root(m);
            for (unsigned i=0;i<m;++i) {
                auto current=wheels.restart(id);
                for (unsigned j=i;j<m;++j) {
                    distinct[m][i][j]=wheels[current].fresh;
                    current=wheels.step(current,j);
                }
                id=wheels.step(id,i);
            }
        }
    }

    double score(unsigned size,uint64_t mask) {
        uint64_t code=(uint64_t(size)<<maxCells)|mask;
        auto& e=cache[(code*0x9e3779b97f4a7c15ULL)>>(64-15)];
        if (code!=e.label) e={code,evaluate(size,mask)};
        return e.value;
    }

    double increment(const Partial& s,unsigned a,unsigned pos) {
        unsigned m=kernel.sizes[a];
        auto mask=s.masks[a];
        return score(m,mask|(1ULL<<order.placement[pos]))/score(m,mask);
    }

    double proposal(Partial const& s,Cell cell,unsigned pos,double* weights) {
        unsigned offset=pos<order.boundary?pos:pos-order.boundary;
        auto const p=kernel.model.probabilities[std::min(kernel.span,offset+1)].data()+s.context*kernel.base;
        if (!cell.first) {
            unsigned a=s.key[cell.id]/width;
            return weights[a]=p[a]*increment(s,a,pos);
        }
        uint64_t prior=pos<order.boundary?0:(1ULL<<order.boundary)-1;
        for (unsigned c=0;c<kernel.base;++c) {
            unsigned used=std::popcount(s.masks[c]);
            unsigned before=std::min<unsigned>(limit,std::popcount(s.masks[c]&prior));
            weights[c]=p[c]*distinct[kernel.sizes[c]][before][used];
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
        s.masks[a]|=1ULL<<order.placement[pos];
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
        if (data.boundary!=order.boundary || order.order.size()!=data.path.size())
            throw std::invalid_argument("Observation and page sizes differ");
        unsigned start=0;
        return particles.sample(Partial{},data,seed,
            [&](Partial& s,Cell cell,unsigned pos,Stream& rng){ return advance(s,cell,start+pos,rng); },
            [&](Partial& s){ start=order.boundary; s.context=0; },
            [&](Partial const& s,double p){
                if constexpr (!std::is_same_v<Project,std::nullptr_t>) {
                    State trace(wheels,kernel.sizes,kernel.base);
                    order.restore(s.key,trace,wheels,kernel);
                    trace.context=s.context;
                    project(trace,p);
                }
            });
    }
};
}
