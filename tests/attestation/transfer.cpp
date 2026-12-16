#include "../../src/attestation/transfer.hpp"
#include <cassert>
#include <random>

using namespace attestation::transfer;

std::vector<std::string> classes(View order,View spelling) {
    std::vector<std::string> result(26);
    for (size_t j=0;j<order.size();++j)
        if (j==order.find(order[j])) result[spelling[j]-'A']+=order[j];
    return result;
}

bool direct(std::vector<std::string> const& groups,View order,Sites p,Path const& route) {
    std::string x;
    for (int j:route) x+=signs[p[j]];
    for (auto& g:groups) if (!rotations_fit(g,x,order)) return false;
    return true;
}

int main() {
    std::mt19937 rng(932191);
    auto slots=attestation::positions::singleton();
    for (int batch=0;batch<3;++batch) {
        Cycles packed;
        std::vector<std::vector<std::string>> groups;
        std::vector<std::string> orders;
        for (int i=0;i<128;++i) {
            std::string route(signs);
            std::shuffle(route.begin(),route.end(),rng);
            std::array<char,128> key{};
            for (char c:route) key[c]='A'+rng()%(5+batch*7);
            if (i%3) {
                key['C']='Z';
                key['9']='Y';
                key['O']='X';
            }
            std::string y;
            for (auto c:route) y+=key[c];
            orders.push_back(route);
            groups.push_back(classes(route,y));
            bool live=packed.add(route,y,Bits(1)<<i);
            bool allowed=true;
            for (auto& g:groups.back()) allowed &= rotations_fit(g,"",route);
            assert(live==allowed);
        }
        for (int n=0;n<128;++n) {
            std::shuffle(slots.begin(),slots.end(),rng);
            Sites p;
            std::copy_n(slots.begin(),5,p.begin());
            for (auto path:{original,folded}) {
                Bits expected=0;
                for (int i=0;i<128;++i)
                    if (direct(groups[i],orders[i],p,path)) expected|=Bits(1)<<i;
                auto bits=packed.compatible(p,path,packed.eligible);
                assert(bits==expected);
                Bits decoded=0;
                each(bits,[&](int i){
                    assert(!(decoded&(Bits(1)<<i)));
                    decoded|=Bits(1)<<i;
                });
                assert(decoded==expected);
            }
        }
    }
}
