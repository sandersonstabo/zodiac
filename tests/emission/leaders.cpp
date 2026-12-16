#include "../../src/emission/leaders.hpp"
#include "../../src/emission/stencil.hpp"
#include <cassert>
#include <map>

using namespace emission;

void check(unsigned span,bool flat,std::string const& cipher="AENz0K0M0[NAM") {
    unsigned base=9;
    Stream random(1983+span);
    linkage::Model model(base,span);
    for (unsigned i=1;i<model.probabilities.size();++i) {
        auto& table=model.probabilities[i];
        for (unsigned j=0;j<table.size();j+=base) {
            double sum=0;
            for (unsigned k=0;k<base;++k) sum+=table[j+k]=flat?1:random.unit()+.2;
            for (unsigned k=0;k<base;++k) table[j+k]/=sum;
        }
    }
    model.validate();
    Factorization factors(model,cipher,"ANz0MK","E[");
    auto found=leaders::find(factors,137);
    std::string names="ABCDEFGHI";
    std::vector<leaders::Entry> candidates;
    std::map<std::string,double> prefixes;
    do {
        std::string word;
        for (char c:cipher) word+=names.at(std::string_view("AENz0KM[").find(c));
        double p=languageWeight(model,word);
        prefixes[word.substr(0,5)]+=p;
        candidates.push_back({word,p});
    } while (std::next_permutation(names.begin(),names.end()));
    assert(found.count==candidates.size());
    std::partial_sort(candidates.begin(),candidates.begin()+137,candidates.end(),leaders::Better{});
    assert(found.top.size()==137);
    for (unsigned i=0;i<found.top.size();++i) {
        auto const& p=found.top[i];
        assert(p.text==candidates[i].text);
        assert(std::abs(p.mass/candidates[i].mass-1)<1.e-12);
    }
    for (unsigned i=0;i<found.starts.size();++i) {
        auto p=prefixes[leaders::opening(base,i)];
        assert(std::abs(found.starts[i]-p)<=p*1.e-12);
    }
}

int main() {
    check(1,true);
    check(3,false);
    check(5,false);
    check(3,false,"AENz0K0M0N[AM");
    check(5,false,"AENz0K0MN0[AM");
    check(5,false,"AENz0K0M[N0AM");
}
