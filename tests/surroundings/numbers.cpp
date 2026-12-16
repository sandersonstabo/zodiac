#include "../../src/surroundings/numbers.hpp"
#include <cassert>
#include <random>
#include <set>

using namespace surroundings;

struct Check {
    Size n{};
    std::set<std::pair<unsigned,unsigned>> pairs;
};

void verify(Cells cells, Parts parts) {
    NumberPairs model{};
    model.add(cells,parts);
    std::array<Check,2> brute{};
    std::string text(cells.size(),'A');
    auto count=[&](unsigned end, std::string_view s) {
        unsigned errors=0;
        for (unsigned j=0;j<s.size();++j) errors+=text[end-s.size()+j]!=s[j];
        return errors;
    };
    auto expand=[&](auto& self,unsigned offset)->void {
        if (offset<cells.size()) {
            each(cells[offset],[&](unsigned j) {
                text[offset]='A'+j;
                self(self,offset+1);
            });
            return;
        }
        for (unsigned i=0;i<numbers.size();++i) {
            if (numbers[i].empty() || numbers[i].size()>parts[0]) continue;
            unsigned a=count(parts[0],numbers[i]);
            if (a>1) continue;
            for (unsigned j=0;j<numbers.size();++j) {
                if (numbers[j].empty() || numbers[j].size()>parts[1]) continue;
                unsigned b=count(parts[0]+parts[1],numbers[j]);
                if (a+b<2) {
                    ++brute[a+b].n;
                    brute[a+b].pairs.insert({i,j});
                }
            }
        }
    };
    expand(expand,0);
    auto check=[&](Witnesses const& x,Check const& y) {
        assert(x.count==y.n && x.total()==y.pairs.size());
        for (auto [i,j]:y.pairs) assert((x.pairs[i]>>j)&1);
    };
    check(model.exact,brute[0]);
    check(model.edited,brute[1]);
}

int main() {
    std::mt19937 rng(2978799);
    for (unsigned n=0;n<180;++n) {
        Cells domain{};
        std::string a(numbers[rng()%numbers.size()]),b(numbers[rng()%numbers.size()]);
        unsigned first=a.size(),second=b.size();
        while (first+second<19 && rng()%3==0) ++first;
        while (first+second<19 && rng()%3==0) ++second;
        std::string p=std::string(first-a.size(),'F')+a+std::string(second-b.size(),'I')+b;
        p.resize(19,'Z');
        for (unsigned j=0;j<19;++j) domain[j]=letter(p[j]);
        for (unsigned j=0;j<n%4;++j) domain[rng()%19]=letter('A'+rng()%26);
        for (unsigned j=0;j<8;++j) domain[rng()%19]|=letter('A'+rng()%26);
        verify(domain,{first,second,19-first-second});
    }
}
