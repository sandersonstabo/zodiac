#include "../../src/emission/selection.hpp"
#include <cassert>
#include <unordered_set>

using namespace emission;

int main() {
    unsigned base=9;
    Stream rng(79023);
    linkage::Model p(base,3);
    for (unsigned i=1;i<p.probabilities.size();++i) {
        auto& table=p.probabilities[i];
        for (unsigned j=0;j<table.size();j+=base) {
            double sum=0;
            for (unsigned k=0;k<base;++k) sum+=table[j+k]=rng.unit()+.2;
            for (unsigned k=0;k<base;++k) table[j+k]/=sum;
        }
    }
    p.validate();
    std::vector<std::string> sample;
    std::string names="ABCDEFGHI";
    std::unordered_set<std::string> all;
    do {
        std::string text;
        for (unsigned i:{0,1,2,3,4,5,4,6,4,7,2,0,6}) text+=names[i];
        if (names.starts_with("ABCDE") || names.starts_with("BACDE")) all.insert(text);
        if (sample.size()<11 || names=="IHGFEDCBA") {
            sample.push_back(text);
            all.insert(text);
        }
    } while (std::next_permutation(names.begin(),names.end()));
    selection::Domain domain(p,sample,{"ABCDE","BACDE","ABCDE"});
    assert(domain.rows.size()==all.size());
    assert(domain.classes.size()==4);
    Counts sizes{3,2,4,5,1,1,2,4,7};
    Coordinate tree(base,sizes,domain.weights);
    Availability left=allSlots(base);
    for (unsigned i=0;i<base;++i) left[i]=i/9.;
    std::vector<double> scores(all.size());
    for (auto const& [code,list]:domain.members) {
        double probability=tree.scale*domain.prior[0];
        auto shared=decode(base,code);
        unsigned prefix=0;
        for (unsigned i=0;i<5;++i) {
            prefix=prefix*base+shared[i];
            probability*=tree.byDepth[i+1][prefix];
        }
        domain.accumulate(code,left,probability,scores);
    }
    std::vector<double> expected(4);
    for (unsigned i=0;i<domain.rows.size();++i) {
        auto const& text=domain.rows[i].text;
        assert(all.erase(text)==1);
        auto mass=languageWeight(p,text);
        for (auto j:{0,1,3,7,9}) mass/=sizes[text[j]-'A'];
        for (auto j:{2,4,5}) mass*=left[text[j]-'A'];
        assert(std::abs(mass-scores[i])<=mass*1.e-12);
        expected[0]+=mass;
        if (std::find(sample.begin(),sample.end(),text)!=sample.end()) expected[1]+=mass;
        if (text.starts_with("ABCDE")) expected[2]+=mass;
        if (text.starts_with("BACDE")) expected[3]+=mass;
    }
    auto result=domain.classify(scores);
    for (unsigned i=0;i<expected.size();++i)
        assert(std::abs(result[i]/expected[i]-1)<1.e-12);
}
