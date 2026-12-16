#include "../../src/emission/trial.hpp"
#include <cassert>

using namespace emission;

void check(Adaptive& pool,unsigned c,unsigned ratio,double e,std::string const& s,unsigned cut) {
    auto id=pool.root(c);
    double product=1;
    for (unsigned j=0;j<s.size();++j) {
        if (j==cut) id=pool.restart(id);
        unsigned k=s[j]-'a';
        product*=pool[id].chance[k];
        id=pool.step(id,k);
    }
    History h;
    h.add(s.substr(0,cut));
    h.add(s.substr(cut));
    auto weights=capacityPrior(c,ratio);
    CapacityWeights terms{};
    double total=0;
    for (unsigned m=h.names.size();m<=limit;++m) {
        terms[m]=Profile(m,h).likelihood(e)*weights[m];
        total+=terms[m];
    }
    assert(std::abs(product/total-1)<1.e-11);
    for (unsigned m=1;m<=limit;++m)
        assert(std::abs(pool[id].probability[m]-terms[m]/total)<1.e-11);
}

void histories(Adaptive& pool,double e,unsigned ratio,std::string const& path,unsigned names) {
    if (path.size()<5) {
        for (unsigned i=0;i<=names;++i)
            histories(pool,e,ratio,path+char('a'+i),std::max(names,i+1));
        return;
    }
    for (unsigned c:{1u,4u,7u}) for (unsigned cut=0;cut<=path.size();++cut)
        check(pool,c,ratio,e,path,cut);
}

int main() {
    for (auto e:{.33,.85,1.}) for (auto ratio:{2u,4u}) {
        Adaptive pool(e,ratio);
        histories(pool,e,ratio,"",0);
        for (unsigned i=0;i<=9;++i) check(pool,3,ratio,e,"abcdeffga",i);
    }
    linkage::Model p(26,1);
    std::fill(p.probabilities[1].begin(),p.probabilities[1].end(),1./26);
    Population<Restricted> ordinary(4096);
    Population<State> simple(4096);
    for (auto const& code:{"z340","z408"}) {
        Settings s(code);
        Kernel k(p,s.capacity);
        auto pair=examples("target",1).at(0);
        Observation x(pair.x,"");
        auto expected=trial::recover(k,s.solved,x,ordinary,4,371);
        Adaptive pool(s.solved,4);
        auto actual=trial::adapt(k,pool,x,simple,4,371);
        assert(std::abs(actual.joint.logMean()-expected.joint.logMean())<1.e-10);
        for (unsigned i=0;i<8;++i) for (unsigned a=0;a<26;++a) {
            auto t=expected.pooled.probabilities(i)[a];
            assert(std::abs(actual.pooled.probabilities(i)[a]-t)<1.e-10);
        }
        Wheels fixed(s.solved);
        auto y=trial::adapt(k,fixed,pair.reading(),simple,4,842);
        auto baseline=trial::recover(k,s.solved,pair.reading(),ordinary,4,842);
        assert(std::abs(y.joint.logMean()-baseline.joint.logMean())<1.e-9);
    }
}
