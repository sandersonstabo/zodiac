#pragma once

#include "../linkage/model.hpp"
#include "wheels.hpp"
#include <random>

namespace emission {
constexpr unsigned maxCells=45;
struct Cell { uint8_t id; bool first; };

struct Observation {
    std::string labels;
    std::vector<Cell> path;
    unsigned boundary;
    Observation(std::string_view x,std::string_view y) : boundary(x.size()) {
        if (x.size()+y.size()>maxCells || x.empty()) throw std::invalid_argument("Invalid pair of fragments");
        for (auto const s:{x,y}) for (char c:s) {
            auto it=labels.find(c);
            bool first=it==labels.npos;
            if (first) {
                it=labels.size();
                labels+=c;
            }
            path.push_back({uint8_t(it),first});
        }
    }
};

struct Stream {
    std::mt19937_64 generator;
    explicit Stream(uint64_t seed) : generator(seed) {}
    double unit() { return (generator()>>11)*0x1.0p-53; }
};

struct State {
    std::array<uint32_t,26> nodes{};
    std::array<uint8_t,maxCells> key{};
    unsigned context=0;

    template<class Pool>
    State(Pool const& w,Counts const& m,unsigned base) {
        for (unsigned a=0;a<base;++a) nodes[a]=w.root(m[a]);
    }

    template<class Pool>
    void reset(Pool& w,unsigned base) {
        context=0;
        for (unsigned a=0;a<base;++a) nodes[a]=w.restart(nodes[a]);
    }
};

struct Kernel {
    linkage::Model const& model;
    unsigned base,span,modulus;
    Counts sizes;
    Kernel(linkage::Model const& p,Counts counts)
        : model(p),base(p.base),span(p.degree),modulus(linkage::cells(p.base,p.degree-1)),sizes(counts) {
        for (unsigned a=0;a<base;++a) if (!sizes[a] || sizes[a]>limit)
            throw std::invalid_argument("Out of bounds count of signs");
    }

    double const* row(State const& s,unsigned position) const {
        return model.probabilities[std::min(span,position+1)].data()+s.context*base;
    }

    template<bool single=false,class Pool>
    double advance(State& s,Pool& w,Cell cell,unsigned pos,Stream& rng) const {
        auto p=row(s,pos);
        double total=0;
        unsigned a,code;
        if (cell.first) {
            double weights[26];
            #pragma omp simd reduction(+:total)
            for (unsigned c=0;c<base;++c) {
                auto const& node=w[s.nodes[c]];
                weights[c]=p[c]*(single?double(!node.seen):node.fresh);
                total+=weights[c];
            }
            if (!(total>0)) return 0;
            auto u=total*rng.unit();
            unsigned last=0;
            for (a=0;a<base;++a) {
                if (weights[a]>0) last=a;
                u-=weights[a];
                if (u<0) break;
            }
            if (a==base) a=last;
            code=w[s.nodes[a]].seen;
            s.key[cell.id]=uint8_t(a*width+code);
        } else {
            a=s.key[cell.id]/width;
            code=s.key[cell.id]%width;
            total=p[a]*(single?1:w[s.nodes[a]].chance[code]);
        }
        if (!single || cell.first) s.nodes[a]=w.step(s.nodes[a],code);
        s.context=(s.context*base+a)%modulus;
        return total;
    }
};

struct EstimatePair {
    double first=0,pair=0,minEss=1;
    unsigned resamples{};
};

template<class Particle>
class Population {
    unsigned n;
    std::vector<Particle> at,next;
    std::vector<double> weights;

    void resample(double total,Stream& rng) {
        next.clear();
        unsigned j=0;
        double cumulative=weights[j],scale=total/n;
        for (unsigned i=0;i<n;++i) {
            double point=(i+rng.unit())*scale;
            while (j+1<n && cumulative<=point) cumulative+=weights[++j];
            next.push_back(at[j]);
        }
        at.swap(next);
        std::fill(weights.begin(),weights.end(),1.0);
    }

public:
    explicit Population(unsigned particles) : n(particles),weights(n) {
        if (!n) throw std::invalid_argument("Empty particle population");
        at.reserve(n);
        next.reserve(n);
    }

    template<class Advance,class Reset,class Project>
    EstimatePair sample(Particle const& initial,Observation const& data,uint64_t seed,
                        Advance const& advance,Reset const& reset,Project const& project) {
        at.assign(n,initial);
        std::fill(weights.begin(),weights.end(),1.0);
        Stream rng(seed);
        EstimatePair out;
        double prev=n;
        for (unsigned j=0;j<data.path.size();++j) {
            bool end=j+1==data.path.size();
            unsigned pos=j<data.boundary?j:j-data.boundary;
            if (j==data.boundary) for (auto& s:at) reset(s);
            double total=0,sq=0;
            for (unsigned k=0;k<n;++k) {
                if (weights[k]==0) continue;
                auto z=advance(at[k],data.path[j],pos,rng);
                double a=weights[k]*=z;
                total+=a;
                sq+=a*a;
            }
            if (!(total>0)) throw std::runtime_error("No feasible particles");
            out.pair+=std::log(total/prev);
            if (j+1==data.boundary) out.first=out.pair;
            prev=total;
            double fraction=total*total/(sq*n);
            out.minEss=std::min(out.minEss,fraction);
            if (!end && fraction<0.5) {
                resample(total,rng);
                ++out.resamples;
                prev=n;
            }
        }
        for (unsigned k=0;k<n;++k) if (weights[k]>0) project(at[k],weights[k]/prev);
        return out;
    }
};

class Filter {
    Kernel const& kernel;
    Population<State> population;

public:
    Filter(Kernel const& k,unsigned particles) : kernel(k),population(particles) {}

    template<class Project>
    EstimatePair run(Wheels& w,Observation const& data,uint64_t seed,Project const& project) {
        return population.sample(State(w,kernel.sizes,kernel.base),data,seed,
            [&](State& s,Cell cell,unsigned pos,Stream& rng){ return kernel.advance(s,w,cell,pos,rng); },
            [&](State& s){ s.reset(w,kernel.base); },project);
    }
    EstimatePair run(Wheels& w,Observation const& data,uint64_t seed) {
        return run(w,data,seed,[](State const&,double){});
    }
};
}
