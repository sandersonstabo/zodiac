#include "../../src/turns/domain.hpp"
#include <cassert>
#include <iostream>

namespace {
std::string projection(std::string const& word,std::string const& signs) {
    std::string result;
    for (char c:word) if (signs.find(c)!=signs.npos) result+=c;
    return result;
}

bool gap(std::string const& signs,std::string s,std::string t,unsigned budget) {
    if (rotations_fit(signs,s,t)) return true;
    if (budget==0) return false;
    for (auto* word:{&s,&t})
        for (unsigned i=1;i<word->size();++i)
            for (char c:signs) {
                word->insert(i,1,c);
                bool ok=gap(signs,s,t,budget-1);
                word->erase(i,1);
                if (ok) return true;
            }
    return false;
}

bool admits(char a,std::string const& signs,std::string const& x,std::string const& y) {
    if (a=='I' && signs.size()>2) return false;
    if (a=='N' && signs.size()>3) return false;
    if (a=='S' && signs.size()>3) return false;
    auto s=projection(x,signs),t=projection(y,signs);
    return gap(signs,s,t,a=='N'?2:(a=='I'||a=='S'));
}
}

int main() {
    using namespace turns;
    auto x=read_pattern("z13").symbols,y=read_pattern("z32").symbols;
    for (unsigned r=15;r<=20;++r) {
        Domain d(x,y,r);
        for (char a='A';a<='Z';++a) {
            for (unsigned bits=0;bits<(1u<<d.free.size());++bits) {
                std::string selected;
                for (unsigned i=0;i<d.free.size();++i) if (bits>>i&1) selected+=d.free[i];
                auto order=d.ordered(a,selected);
                bool actual=admits(a,order,x,y),forecast=d.allows(a,selected);
                if (actual!=forecast) std::cerr<<r<<" "<<a<<" "<<selected<<" "<<order<<"\n";
                assert(actual==forecast);
                if (!forecast) continue;
                Cycle cycle;
                for (auto const* text:{&x,&y}) {
                    char last=0;
                    for (char c:projection(*text,order)) {
                        cycle.add(c,last);
                        last=c;
                    }
                }
                assert(cycle.signs.size()==order.size());
                auto skips=evaluate(order,cycle.steps).skips;
                assert(skips==(a=='N'?2:(a=='I'||a=='S')));
            }
        }
    }
}
