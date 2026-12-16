#include "../../src/emission/panel.hpp"
#include <cassert>
#include <iostream>

using namespace emission;

unsigned matched(std::string const& s,std::string const& t) {
    auto names=Observation(s,"").labels;
    return std::count_if(names.begin(),names.end(),[&](char c){return t.find(c)!=t.npos;});
}

void check(std::string const& code) {
    auto rows=examples(code,64);
    for (unsigned j=0;j<rows.size();++j) {
        auto pair=rows[j];
        assert(pair.start+13<=pair.finish || pair.finish+32<=pair.start);
        auto permuted=pair.shuffled(234+j);
        assert(matched(pair.x,pair.y)==5);
        assert(matched(permuted.x,permuted.y)==5);
        for (size_t i=0;i<pair.y.size();++i) for (size_t k=0;k<pair.y.size();++k)
            assert((pair.y[i]==pair.y[k])==(permuted.y[i]==permuted.y[k]));
        for (auto const& r:panel()) {
            auto observed=pair.apply(r.inverse());
            auto hidden=observed.apply(r);
            assert(hidden.x==pair.x && hidden.y==pair.y);
            auto data=hidden.reading();
            Sequence schedule(data,r.x,r.y);
            std::string restored;
            for (auto const& c:schedule.order) restored+=data.labels[c.id];
            assert(restored==observed.x+observed.y);
        }
    }
}

int main() {
    check("z408");
    check("z340");
    linkage::Model p(4,1);
    p.probabilities[1]={.1,.2,.3,.4};
    p.validate();
    Kernel k(p,{1,2,3,4});
    Filter run(k,100);
    Wheels w(1);
    for (auto data:{Observation("AABCDC","BDDF"),Observation("BDDF","AABCDC")}) {
        double expected=1;
        for (unsigned n=0;n<data.labels.size();++n) expected*=10-n;
        expected/=std::pow(10,data.path.size());
        for (unsigned i=0;i<30;++i) {
            auto f=run.run(w,data,227+i);
            assert(std::abs(std::exp(f.pair)/expected-1)<1e-12);
        }
    }
    std::cout<<"Uniform cancellation, hidden order and shuffled labels verified\n";
}
