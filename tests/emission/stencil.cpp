#include "../../src/emission/coarsening.hpp"
#include <cassert>
#include <set>

using namespace emission;

void check(double e) {
    Counts sizes{2,3,2,4};
    linkage::Model p(4,2);
    p.probabilities[1]={.2,.4,.3,.1};
    p.probabilities[2]={.4,.1,.1,.4,.15,.45,.05,.35,.2,.1,.3,.4,.05,.3,.6,.05};
    p.validate();
    Kernel k(p,sizes);
    Wheels w(e);
    Observation y("dbcde","");
    std::vector<ReadingChoice> choices;
    for (std::string text:{"ABC","ABD","ACB","ADC"})
        choices.push_back({text,text.substr(1),languageWeight(p,text)});
    Stencil stencil(sizes,choices,{1,2},"A");
    std::array<double,4> target{};
    for (unsigned i=0;i<choices.size();++i) {
        auto const& candidate=choices[i];
        for (char a='A';a<='D';++a) for (char b='A';b<='D';++b) {
            std::string text=a+candidate.linked+a+b;
            double truth=0;
            if (a!=b || (a!='A' && candidate.linked.find(a)==std::string::npos) || sizes[a-'A']>=3) {
                auto model=profiles({{"abc",candidate.text},{"dbcde",text}},sizes);
                truth=candidate.prior/stencil.prior*languageWeight(p,text)*std::exp(logScore(model,e));
            }
            Tagged state(w,sizes,4);
            double mass=stencil.scale();
            for (unsigned j=0;j<text.size() && mass>0;++j) {
                auto c=y.path[j];
                unsigned x=text[j]-'A';
                auto const& node=w[state.nodes[x]];
                unsigned ordinal=c.first?node.seen:state.key[c.id]%width;
                mass*=k.row(state,j)[x]*node.chance[ordinal];
                if (c.first) mass*=stencil.adjust(state,node,j,x);
                if (stencil.required[j]) state.branch=stencil.tree[state.branch].child[x];
                if (mass>0) {
                    state.nodes[x]=w.step(state.nodes[x],ordinal);
                    state.key[c.id]=x*width+ordinal;
                    state.context=x;
                }
            }
            assert(std::abs(mass-truth)<1.e-15);
            target[i]+=truth;
        }
    }
    Population<Tagged> population(4096);
    std::array<double,4> mean{};
    unsigned rounds=128;
    for (unsigned seed=0;seed<rounds;++seed) {
        std::array<double,4> weights{};
        auto estimate=stencil.run(k,population,w,y,seed,[&](int j,double v,Tagged const&){weights.at(j)+=v;});
        for (unsigned j=0;j<4;++j) mean[j]+=weights[j]*std::exp(estimate.first)*stencil.scale()/rounds;
    }
    for (unsigned i=0;i<4;++i) assert(std::abs(mean[i]/target[i]-1)<.06);
}

int main() {
    for (double e:{.33,.85,1.}) check(e);
    linkage::Model p(26,1);
    for (auto& x:p.probabilities[1]) x=1./26;
    auto readings=singleRepairs(p);
    std::set<std::string> keys,texts;
    auto x=read_pattern("z13"),y=read_pattern("z32");
    for (auto const& r:readings) {
        assert(x.matches(r.text));
        assert(Pattern(r.text).distinct.size()==8);
        assert(r.text[4]=='O' && r.text[5]=='T' && r.text.substr(10,2)=="MA");
        assert((r.text[3]=='N')!=(r.text[12]=='N'));
        std::string linked;
        for (auto label:y.symbols) {
            auto j=x.symbols.find(label);
            if (j!=x.symbols.npos) linked+=r.text[j];
        }
        assert(linked==r.linked);
        assert(keys.insert(linked).second);
        assert(texts.insert(r.text).second);
    }
    assert(keys.size()==15960);
    for (auto mode:{Scope::early,Scope::late,Scope::both,Scope::full}) {
        Coarsening obs(readings,mode);
        Stencil stencil(inventory("z408"),obs.choices,obs.positions,obs.reserved);
        std::vector<double> sums(obs.choices.size());
        for (unsigned i=0;i<readings.size();++i) {
            auto j=obs.group[i];
            auto const& v=obs.choices[j];
            assert(std::abs(obs.inside[i]*v.prior/readings[i].prior-1)<1.e-13);
            std::string word;
            for (auto p:obs.positions) word+=readings[i].text[x.symbols.find(y.symbols[p])];
            assert(word==v.linked);
            sums[j]+=obs.inside[i];
        }
        for (double mass:sums) assert(std::abs(mass-1)<1.e-12);
    }
}
