#include "../../src/emission/wheel.hpp"
#include <cassert>
#include <iostream>
#include <map>

using namespace emission;

template<class Tree>
void slots(unsigned m,unsigned remaining,std::string const& prefix,Tree const& f) {
    if (!remaining) {
        f(prefix);
        return;
    }
    for (unsigned i=0;i<m;++i) slots(m,remaining-1,prefix+char('a'+i),f);
}

std::string pattern(std::string_view actual) {
    std::string key,canonical;
    for (auto c:actual) {
        if (key.find(c)==key.npos) key+=c;
        canonical+=char('a'+key.find(c));
    }
    return canonical;
}

double trace(std::string_view path,unsigned cut,unsigned m,double e) {
    double product=1;
    for (unsigned i=0;i<path.size();++i) {
        if (!i || i==cut) product/=m;
        else product*=e/m+(1-e)*((path[i-1]-'a'+1)%m==unsigned(path[i]-'a'));
    }
    return product;
}

int main() {
    for (unsigned m=1;m<=5;++m) for (auto e:{0.,0.13,0.48,1.}) for (unsigned cut=1;cut<=6;++cut) {
        std::map<std::string,double> collapsed;
        slots(m,6,"",[&](std::string const& t) {
            collapsed[pattern(t)]+=trace(t,cut,m,e);
        });
        double total=0;
        for (auto const& [name,p]:collapsed) {
            History h;
            h.add(name.substr(0,cut));
            h.add(name.substr(cut));
            double v=Profile(m,h).likelihood(e);
            assert(std::abs(v-p)<1e-12);
            History reversed;
            auto t=std::string(name.rbegin(),name.rend());
            reversed.add(t.substr(0,6-cut));
            reversed.add(t.substr(6-cut));
            assert(std::abs(Profile(m,reversed).likelihood(e)-v)<1e-12);
            total+=v;
        }
        assert(std::abs(total-1)<1e-12);
    }
    for (auto m:{6u,7u}) for (auto path:{"abcdba","abcdef","aaaabb","caadcb"}) {
        History h;
        h.add(path);
        double probability=0;
        slots(m,6,"",[&](std::string const& t){
            if (pattern(t)==pattern(path)) probability+=trace(t,6,m,0.33);
        });
        assert(std::abs(Profile(m,h).likelihood(0.33)-probability)<1e-11);
    }
    std::cout<<"Repeated slots, split phases, summed rotations and time reversal verified\n";
}
