#include "../../src/surroundings/boxes.hpp"
#include <cassert>
#include <iostream>
#include <random>

using namespace surroundings;

void verify(Layout const& p,unsigned budget,std::mt19937& rng) {
    std::vector<Cells> boxes;
    Partition(p,budget).enumerate([&](Cells const& c) {boxes.push_back(c);});
    for (unsigned trial=0;trial<240;++trial) {
        Key k=p.fixed;
        if (!boxes.empty() && trial%2) {
            auto const& box=boxes[rng()%boxes.size()];
            for (unsigned i=0;i<19;++i) {
                auto mask=box[i];
                unsigned n=rng()%std::popcount(mask);
                while (n--) mask&=mask-1;
                k[p.outside[i]]=char('A'+std::countr_zero(mask));
            }
        } else for (char c:p.free) k[c]=char('A'+rng()%26);
        unsigned count=0;
        for (auto const& box:boxes) {
            unsigned i=0;
            while (i<19 && (box[i]&letter(k[p.outside[i]]))) ++i;
            count+=i==19;
        }
        assert(count==unsigned(minimum(p.x,p.y,k,budget)<=budget));
    }
}

int main() {
    auto x=read_pattern("z13").symbols,y=read_pattern("z32").symbols;
    std::mt19937 rng(9012);
    Key base{};
    assert(assign(base,x,"IAMNOTONOYMIN"));
    Size total=0;
    for (unsigned r=15;r<=20;++r) {
        Layout p(x,y,r,9,base);
        Size count=0,loose=0;
        ordinary(p,[&](Cells const& c){loose+=size(c);});
        Partition(p,4).enumerate([&](Cells const& c){count+=size(c);});
        assert(loose==p.unconstrained());
        assert(count==(r==20?147116550227732820ull:120456801622080000ull));
        total+=count;
        verify(p,4,rng);
    }
    assert(total==749400558338132820ull);
    Key key{};
    assert(assign(key,x,"ABMNOTONOIMAN"));
    for (unsigned i:{15u,18u,21u}) for (unsigned budget:{3u,4u}) {
        Layout p(x,y,5,i,key);
        verify(p,budget,rng);
    }
    for (unsigned trial=0;trial<16;++trial) {
        Layout p(x,y,5,15,key);
        auto k=p.fixed;
        for (size_t i=3;i<p.free.size();++i) k[p.free[i]]=char('A'+rng()%26);
        Layout small(x,y,5,15,k);
        unsigned bound=4;
        Size brute=0,fast=0;
        for (char a='A';a<='Z';++a) for (char b='A';b<='Z';++b) for (char c='A';c<='Z';++c) {
            k[p.free[0]]=a;
            k[p.free[1]]=b;
            k[p.free[2]]=c;
            brute+=minimum(x,y,k,bound)<=bound;
        }
        Partition(small,bound).enumerate([&](Cells const& c){fast+=size(c);});
        assert(brute==fast);
    }
}
