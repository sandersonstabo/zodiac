#pragma once

#include "filter.hpp"

namespace emission {
using CapacityWeights=std::array<double,width>;

inline CapacityWeights capacityPrior(unsigned center,unsigned ratio) {
    if (center<1 || center>limit || ratio<2 || ratio>64)
        throw std::invalid_argument("Invalid capacity prior");
    CapacityWeights p{};
    double sum=0;
    for (unsigned m=1;m<=limit;++m) {
        p[m]=std::pow(double(ratio),-std::abs(int(center)-int(m)));
        sum+=p[m];
    }
    for (auto& u:p) u/=sum;
    return p;
}

struct Mixture {
    unsigned seen{};
    CapacityWeights probability{},chance{};
    std::array<uint32_t,width> component{},children{};
    uint32_t reset{};
    double fresh{};
};

class Adaptive {
    Wheels wheels;
    std::vector<Mixture> nodes;
    std::array<uint32_t,width> centers{};

    uint32_t create(Mixture next) {
        for (unsigned m=1;m<=limit;++m) if (next.probability[m]>0) {
            auto const& node=wheels[next.component[m]];
            if (node.seen!=next.seen) throw std::logic_error("Inconsistent slot histories");
            for (unsigned j=0;j<=next.seen;++j)
                next.chance[j]+=next.probability[m]*node.chance[j];
        }
        next.fresh=next.chance[next.seen];
        auto id=nodes.size();
        nodes.push_back(std::move(next));
        return id;
    }

public:
    Adaptive(double error,unsigned ratio):wheels(error),nodes(1) {
        for (unsigned c=1;c<=limit;++c) {
            Mixture start;
            start.probability=capacityPrior(c,ratio);
            for (unsigned i=1;i<=limit;++i) start.component[i]=wheels.root(i);
            centers[c]=create(start);
            nodes[centers[c]].reset=centers[c];
        }
    }

    uint32_t root(unsigned c) const { return centers.at(c); }
    Mixture const& operator[](uint32_t id) const { return nodes[id]; }

    uint32_t step(uint32_t i,unsigned observed) {
        auto const& here=nodes[i];
        if (observed>here.seen || !(here.chance[observed]>0)) throw std::logic_error("No possible count");
        if (auto child=here.children[observed]) return child;
        Mixture next;
        next.seen=std::max(here.seen,observed+1);
        for (unsigned m=1;m<=limit;++m) if (here.probability[m]>0) {
            auto id=here.component[m];
            auto weight=here.probability[m]*wheels[id].chance[observed]/here.chance[observed];
            if (!(weight>0)) continue;
            next.probability[m]=weight;
            next.component[m]=wheels.step(id,observed);
        }
        auto child=create(std::move(next));
        nodes[i].children[observed]=child;
        return child;
    }

    uint32_t restart(uint32_t i) {
        auto const& here=nodes[i];
        if (here.reset) return here.reset;
        Mixture next;
        next.seen=here.seen;
        next.probability=here.probability;
        for (unsigned m=1;m<=limit;++m) if (here.probability[m]>0)
            next.component[m]=wheels.restart(here.component[m]);
        auto child=create(std::move(next));
        nodes[i].reset=nodes[child].reset=child;
        return child;
    }
};

template<class Pool,class Project>
EstimatePair constrained(Kernel const& k,Pool& pool,Population<State>& population,Observation const& data,
                         uint64_t seed,Project const& project) {
    bool first=true;
    return population.sample(State(pool,k.sizes,k.base),data,seed,
        [&](State& s,Cell c,unsigned j,Stream& rng){
            return first?k.advance<true>(s,pool,c,j,rng):k.advance(s,pool,c,j,rng);
        },[&](State& s){
            first=false;
            s.reset(pool,k.base);
        },project);
}
}
