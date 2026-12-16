#include "../../src/runs/window.hpp"

#include <cassert>
#include <fstream>
#include <random>

namespace {
using namespace runs;
using namespace runs::window;

Alphabet counts(Text const& id) {
    std::ifstream f("data/solutions/"+id+"-key.tsv");
    Alphabet slots{};
    char sign,letter;
    while (f >> sign >> letter) ++slots.at(symbol(letter));
    assert(f.eof());
    return slots;
}

Flags direct(Slots const& slots,Alphabet const& first,Alphabet const& second) {
    auto text=reading(slots);
    unsigned inputs=1;
    std::set<char> used(text.begin(),text.end());
    assert(used.size()==8);
    for (int round=0;round<2;++round) {
        auto early=first,late=second;
        if (round) {
            for (auto& v:early) if (!v) v=1;
            for (auto& v:late) if (!v) v=1;
        }
        for (int extra=0;extra<2;++extra) {
            Text front=text.substr(0,5+extra);
            Text linked{front[0],front[2],front[4]};
            if (extra) linked+=front[5];
            bool allowed=true;
            for (auto c:used)
                if (std::min(early[symbol(c)],late[symbol(c)]) <= (linked.find(c)!=Text::npos)) allowed=false;
            if (!allowed) continue;
            inputs|=1u<<(7+extra+round*2);
            if (early[symbol(front.front())]!=late[symbol(front.front())]) continue;
            int total=0;
            for (char o='A';o<='Z';++o) {
                auto legal=[&](char v,Text const& share) {
                    auto a=early[symbol(v)],b=late[symbol(v)];
                    return a>0 && a==b && (!used.contains(v) || (a>=2 && share.find(v)!=Text::npos));
                };
                if (!legal(o,Text{text[7],text[9]})) continue;
                for (char n='A';n<='Z';++n)
                    if (n!=o && (n==text[0] || legal(n,Text{text[7],text[9],text[1],text[3]}))) ++total;
            }
            if (total) inputs|=1u<<(1+extra+round*4);
            if (total==1 && !round) inputs|=1u<<(3+extra);
        }
    }
    return Flags(inputs);
}

void masks(Inventory const& inventory, Alphabet const& a, Alphabet const& b) {
    std::mt19937 rng(2305351);
    Text abc="ABCDEFGHIJKLMNOPQRSTUVWXYZ";
    for (int i=0;i<50000;++i) {
        std::shuffle(abc.begin(),abc.end(),rng);
        Slots slots;
        for (size_t j=0;j<slots.size();++j) slots[j]=bit(abc[j]);
        auto baseline=direct(slots,a,b);
        assert(inventory.allow(slots)==baseline);
        unsigned units=0;
        auto x=reading(slots);
        if (x.find_first_of("CH")==Text::npos)
            for (auto width:{5u,6u})
                for (unsigned offset:{0u,4u}) {
                    unsigned flag=1u<<(width-4+offset);
                    if (!(baseline&flag)) continue;
                    units|=flag;
                    if (x[0]!='D' && x[2]!='D' && x[4]!='D' && (width==5 || x[5]!='D')) units|=flag<<2;
                }
        assert(unitFlags(baseline,slots)==units);
    }
}

void fill(Inventory const& inventory) {
    std::mt19937 rng(2848591);
    Text abc="ABCDEFGHIJKLMNOPQRSTUVWXYZ";
    for (int i=0;i<4000;++i) {
        std::shuffle(abc.begin(),abc.end(),rng);
        auto a=rng()%8,b=rng()%8;
        Map rule("ABCDEFGH",2);
        rule.at[a]=rule.at[b]=0;
        unsigned result=0,expected=0;
        rule.complete(inventory,abc,[&](Slots const& slots){
            result|=inventory.allow(slots);
        });
        Slots v;
        unsigned seen=0;
        for (size_t j=0;j<8;++j) if (j!=a && j!=b) {
            v[j]=bit(abc[j]);
            seen|=v[j];
        }
        for (char x:abc) if (!(bit(x)&seen))
            for (char y:abc) if (!(bit(y)&seen) && ((x==y)==(a==b))) {
                v[a]=bit(x);
                v[b]=bit(y);
                expected|=inventory.allow(v);
            }
        assert(result==expected);
    }
}
}
int main() {
    auto a=counts("z408"),b=counts("z340");
    Inventory data(a,b);
    masks(data,a,b);
    fill(data);
}
