#pragma once

#include "tensor.hpp"

namespace emission {
struct Coordinate {
    std::array<std::vector<double>,6> byDepth;
    unsigned base;
    double scale;

    Coordinate(unsigned letters,Counts const& sizes,std::vector<double> const& prior)
        :base(letters),scale(0) {
        if (prior.size()!=linkage::cells(base,5)) throw std::invalid_argument("Invalid common-letter table");
        for (unsigned d=0;d<=5;++d) byDepth[d].resize(linkage::cells(base,d));
        for (unsigned j=0;j<base;++j) if (!sizes[j]) throw std::invalid_argument("Empty sign set");
        for (unsigned code=0;code<prior.size();++code) if (prior[code]) {
            unsigned product=1;
            for (auto a:decode(base,code)) product*=sizes[a];
            byDepth[5][code]=prior[code]/product;
        }
        for (unsigned d=5;d>0;--d) {
            auto& children=byDepth[d];
            auto& parents=byDepth[d-1];
            for (unsigned j=0;j<parents.size();++j) {
                auto segment=children.data()+j*base;
                for (unsigned i=0;i<base;++i) parents[j]+=segment[i];
                if (parents[j]>0) {
                    for (unsigned i=0;i<base;++i) segment[i]/=parents[j];
                }
            }
        }
        double total=std::accumulate(prior.begin(),prior.end(),0.);
        if (!(total>0)) throw std::invalid_argument("Empty assignment prior");
        scale=byDepth[0][0]/total;
    }

    static constexpr std::array<unsigned,5> positions{7,8,9,26,28};

    double advance(Tagged& s,Wheels& w,Kernel const& k,Cell cell,unsigned pos,Stream& rng) const {
        auto point=std::find(positions.begin(),positions.end(),pos);
        if (point==positions.end()) return k.advance(s,w,cell,pos,rng);
        auto const* next=byDepth[point-positions.begin()+1].data()+s.branch*base;
        auto const* p=k.row(s,pos);
        double total=0,choices[26];
        for (unsigned a=0;a<base;++a) {
            choices[a]=next[a]*p[a]*w[s.nodes[a]].fresh;
            total+=choices[a];
        }
        if (!(total>0)) return 0;
        double u=total*rng.unit();
        unsigned a=0;
        for (unsigned j=0;j<base;++j) {
            if (choices[j]) a=j;
            if ((u-=choices[j])<0) break;
        }
        s.branch=s.branch*base+a;
        auto ordinal=w[s.nodes[a]].seen;
        s.key[cell.id]=a*width+ordinal;
        s.nodes[a]=w.step(s.nodes[a],ordinal);
        s.context=(s.context*base+a)%k.modulus;
        return total;
    }

    template<class Project>
    double run(Kernel const& k,Population<Tagged>& population,Wheels& w,Observation const& y,
               uint64_t seed,Project const& project) const {
        if (base!=k.base || y.boundary!=y.path.size())
            throw std::invalid_argument("Mismatched language or observation");
        for (auto pos:positions)
            if (!y.path.at(pos).first) throw std::invalid_argument("Expected fresh labels at all shared positions");
        auto outcome=population.sample(Tagged(w,k.sizes,base),y,seed,
            [&](Tagged& s,Cell c,unsigned pos,Stream& rng){return advance(s,w,k,c,pos,rng);},
            [](Tagged&){},project);
        return scale*std::exp(outcome.first);
    }
};

inline Availability freeSlots(Tagged const& s,Wheels const& w,unsigned base) {
    Availability out{};
    for (unsigned a=0;a<base;++a) {
        auto const& node=w[s.nodes[a]];
        out[a]=double(node.size-node.seen)/node.size;
    }
    return out;
}

struct Strata {
    unsigned draws,current=0;
    double mass=0,target=0;
    Stream rng;

    Strata(unsigned n,uint64_t seed):draws(n),rng(seed) {
        target=rng.unit();
    }

    double sample(double p) {
        if (!draws) return p;
        mass+=p*draws;
        if (current==draws || mass<=target) return 0;
        unsigned begin=current;
        do {
            target=(++current)+rng.unit();
        } while (current<draws && mass>target);
        return double(current-begin)/draws;
    }

    void verify() const {
        if (current!=draws) throw std::runtime_error("Incomplete terminal sample");
    }
};

struct Terminal : Strata {
    LetterTensor const& tensor;
    std::vector<double> const& prior;

    Terminal(LetterTensor const& t,std::vector<double> const& f,unsigned n,uint64_t seed)
        :Strata(n,seed),tensor(t),prior(f) {}

    template<class Save>
    void observe(Tagged const& s,Wheels const& w,double p,Save const& save) {
        double adjusted=sample(p);
        if (!adjusted) return;
        auto key=decode(tensor.base,s.branch);
        auto denominator=prior[s.branch];
        double value=tensor.integrate(key,freeSlots(s,w,tensor.base));
        if (!(denominator>0 && value>=0 && value<=denominator*1.0000000001))
            throw std::logic_error("Inconsistent availability weights");
        save(key,adjusted*value/denominator);
    }
};
}
