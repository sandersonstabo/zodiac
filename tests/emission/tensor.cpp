#include "../../src/emission/coordinate.hpp"
#include <cassert>

using namespace emission;

void check(int span,Tail tail) {
    unsigned b=9;
    Stream random(1234+span);
    linkage::Model model(b,span);
    for (unsigned i=1;i<model.probabilities.size();++i) {
        auto& table=model.probabilities[i];
        for (unsigned j=0;j<table.size();j+=b) {
            double sum=0;
            for (unsigned k=0;k<b;++k) sum+=table[j+k]=random.unit()+.1;
            for (unsigned k=0;k<b;++k) table[j+k]/=sum;
        }
    }
    model.validate();
    LetterTensor tensor(model,tail);
    auto exact=tensor.table();
    std::vector<double> truth(exact.size()),adjusted(exact.size());
    Availability available=allSlots(b);
    for (unsigned j=0;j<b;++j) available[j]=j/9.;
    std::string names="ABCDEFGHI";
    do {
        auto [a,e,n,z,o,k,m,h,r]=std::array<char,9>{names[0],names[1],names[2],names[3],names[4],names[5],
                                                     names[6],names[7],names[8]};
        std::string x{a,e,n,z,o,k,o,m,o,h,n,a,m};
        if (tail==Tail::exchanged) std::swap(x[9],x[10]);
        unsigned code=0;
        for (char c:{h,a,m,e,z}) code=b*code+c-'A';
        double p=languageWeight(model,x);
        truth[code]+=p;
        adjusted[code]+=p*available[n-'A']*available[o-'A']*available[k-'A'];
    } while (std::next_permutation(names.begin(),names.end()));
    Counts capacities{2,3,4,5,6,7,2,3,4};
    Coordinate law(b,capacities,exact);
    double normalizer=std::accumulate(truth.begin(),truth.end(),0.);
    for (unsigned j=0;j<exact.size();++j) {
        assert(std::abs(exact[j]-truth[j])<=truth[j]*2.e-13);
        auto key=decode(b,j);
        auto w=tensor.integrate(key,available);
        assert(std::abs(w-adjusted[j])<=adjusted[j]*2.e-13);
        double product=law.scale;
        unsigned prefix=0;
        for (unsigned i=0;i<5;++i) {
            prefix=b*prefix+key[i];
            product*=law.byDepth[i+1][prefix]*capacities[key[i]];
        }
        assert(std::abs(product*normalizer-truth[j])<=truth[j]*2.e-12);
    }
    Wheels wheels(.37);
    Tagged sample(wheels,capacities,b);
    sample.branch=number(b,{1,2,3,4,5});
    sample.nodes[0]=wheels.step(sample.nodes[0],0);
    auto left=freeSlots(sample,wheels,b);
    double fraction=tensor.integrate(decode(b,sample.branch),left)/exact[sample.branch];
    assert(fraction<1 && fraction>.5);
    for (unsigned n:{0,20}) {
        Terminal batch(tensor,exact,n,271);
        double total=0;
        for (double p:{.1,.2,.7}) batch.observe(sample,wheels,p,[&](Shared const& v,double amount) {
            assert(number(b,v)==sample.branch);
            total+=amount;
        });
        batch.verify();
        assert(std::abs(total-fraction)<1.e-12);
    }
}

int main() {
    for (Tail tail:{Tail::printed,Tail::exchanged})
        for (int span:{1,3,4,5}) check(span,tail);
}
