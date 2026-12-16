#pragma once

#include "filter.hpp"

namespace emission {
struct Sequence {
    std::vector<Cell> order;
    std::vector<unsigned> placement;
    unsigned boundary{};

    Sequence(Observation const& data,std::vector<size_t> const& x,std::vector<size_t> const& y)
        : order(data.path.size()),boundary(data.boundary) {
        if (x.size()!=data.boundary || x.size()+y.size()!=data.path.size())
            throw std::invalid_argument("Route length mismatch");
        std::vector<bool> taken(order.size());
        for (unsigned j=0;j<order.size();++j) {
            bool shortSide=j<boundary;
            unsigned dest=shortSide?x[j]:y[j-boundary]+boundary;
            if ((dest<boundary)!=shortSide || taken.at(dest)) throw std::invalid_argument("Invalid route");
            taken[dest]=true;
            placement.push_back(dest);
            order[dest]=data.path[j];
        }
        std::array<bool,maxCells> seen{};
        for (auto& c:order) c.first=!std::exchange(seen[c.id],true);
    }

    double restore(std::array<uint8_t,maxCells> const& key,State& trace,Wheels& target,Kernel const& k) const {
        double ratio=1;
        for (unsigned j=0;j<order.size();++j) {
            if (j==boundary) trace.reset(target,k.base);
            auto cell=order[j];
            unsigned a=key[cell.id]/width;
            auto& nid=trace.nodes[a];
            unsigned ordinal=cell.first?target[nid].seen:trace.key[cell.id]%width;
            if (cell.first) trace.key[cell.id]=a*width+ordinal;
            ratio*=target[nid].chance[ordinal]*k.sizes[a]/(cell.first?k.sizes[a]-ordinal:1);
            nid=target.step(nid,ordinal);
        }
        return ratio;
    }

    double reweight(State const& s,State& trace,Wheels& target,Kernel const& k) const {
        return restore(s.key,trace,target,k);
    }

    double factor(State const& s,Wheels& target,Kernel const& k) const {
        State trace(target,k.sizes,k.base);
        return reweight(s,trace,target,k);
    }
};
}
