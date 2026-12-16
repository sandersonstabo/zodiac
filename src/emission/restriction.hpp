#pragma once

#include "filter.hpp"

namespace emission {
struct Restricted : State {
    std::array<uint8_t,26> times{},initial{};
    using State::State;
};

class Restriction {
    Kernel const& kernel;
    std::array<std::array<double,maxCells+2>,width> full{};
    static constexpr unsigned varied=maxCells+1;

public:
    Restriction(Kernel const& k,double error,double q):kernel(k) {
        if (!(error>=.01 && error<=1 && q>=0 && q<=1)) throw std::invalid_argument("Invalid restriction model");
        for (unsigned m=1;m<=limit;++m) {
            full[m][0]=full[m][varied]=1;
            double likelihood=1;
            for (unsigned t=1;t<=maxCells;++t) {
                double mass=(1-q)*likelihood;
                full[m][t]=mass/(q+mass);
                if (m>1) likelihood*=error/m;
            }
        }
    }

    double weight(Restricted const& s,Wheels const& wheels,Cell cell,unsigned a) const {
        auto const& node=wheels[s.nodes[a]];
        double mix=full[node.size][s.times[a]];
        if (cell.first) return mix*node.fresh;
        auto sign=s.key[cell.id];
        if (a!=sign/width) return 0;
        return mix*node.chance[sign%width]+(sign%width==s.initial[a]?1-mix:0);
    }

    void record(Restricted& s,Wheels& wheels,Cell cell,unsigned a) const {
        unsigned ordinal=cell.first?wheels[s.nodes[a]].seen:s.key[cell.id]%width;
        if (cell.first) s.key[cell.id]=a*width+ordinal;
        auto& t=s.times[a];
        if (t==0) s.initial[a]=ordinal;
        if (t==varied || s.initial[a]!=ordinal) t=varied;
        else ++t;
        s.nodes[a]=wheels.step(s.nodes[a],ordinal);
        s.context=(s.context*kernel.base+a)%kernel.modulus;
    }

    double advance(Restricted& s,Wheels& wheels,Cell cell,unsigned pos,Stream& rng) const {
        auto p=kernel.row(s,pos);
        double total=0;
        unsigned a=0;
        if (!cell.first) {
            a=s.key[cell.id]/width;
            total=p[a]*weight(s,wheels,cell,a);
        } else {
            double choices[26];
            for (unsigned j=0;j<kernel.base;++j) {
                choices[j]=p[j]*weight(s,wheels,cell,j);
                total+=choices[j];
            }
            double pick=total*rng.unit();
            for (unsigned j=0;j<kernel.base;++j) {
                if (choices[j]>0) a=j;
                pick-=choices[j];
                if (pick<0) break;
            }
        }
        if (total>0) record(s,wheels,cell,a);
        return total;
    }

    template<class Project>
    EstimatePair run(Population<Restricted>& population,Wheels& wheels,Observation const& data,bool restrictFirst,
                     uint64_t seed,Project const& project) const {
        bool active=restrictFirst;
        return population.sample(Restricted(wheels,kernel.sizes,kernel.base),data,seed,
            [&](Restricted& s,Cell c,unsigned pos,Stream& rng){
                return active?advance(s,wheels,c,pos,rng):kernel.advance(s,wheels,c,pos,rng);
            },[&](Restricted& s){
                s.reset(wheels,kernel.base);
                active=!restrictFirst;
            },project);
    }
};
}
