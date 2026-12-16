#include "../../src/runs/inverse.hpp"
#include "../../src/runs/sources.hpp"

#include <cassert>
#include <random>

namespace {
using namespace runs;
using namespace runs::inverse;

constexpr View cipher="C9J|#Ok[AMf8?ORTGX6FDVj%HCELzPW9";

bool cycle(View y,Alphabet const& size) {
    std::map<char,char> decode;
    std::map<char,Text> projections;
    for (size_t i=0;i<y.size();++i) {
        auto s=cipher[i];
        if (auto [it,first]=decode.emplace(s,y[i]); !first && it->second!=y[i]) return false;
        projections[y[i]].push_back(s);
    }
    for (auto const& [a,line]:projections) {
        unsigned h=size.at(symbol(a));
        if (!h) return false;
        auto leading=line.substr(0,h);
        if (std::set<char>(leading.begin(),leading.end()).size()!=leading.size()) return false;
        for (unsigned i=h;i<line.size();++i) if (line[i]!=line[i-h]) return false;
    }
    return true;
}

Mask allowed(View y,Alphabet size) {
    if (!cycle(y,size) || y[8]!=y[25]) return 0;
    std::set<char> seen;
    for (size_t i=0;i<y.size();++i) if (seen.insert(cipher[i]).second) --size[symbol(y[i])];
    Mask result=0;
    for (char a='A';a<='Z';++a) {
        auto x=infer(y,a);
        if (std::set<char>(x.begin(),x.end()).size()!=8) continue;
        if (size[symbol(x[2])] && size[symbol(x[4])] && size[symbol(x[5])]) result|=bit(a);
    }
    return result;
}

void compare(View y,Inventory const& check,Alphabet p,Alphabet q) {
    auto result=check.check(y);
    for (unsigned j=0;j<2;++j) {
        if (j) {
            for (Size& a:p) a=std::max(Size(1),a);
            for (Size& a:q) a=std::max(Size(1),a);
        }
        auto both=cycle(y,p) && cycle(y,q);
        assert(result.has(j?PlusCycle:Cycle)==both);
        auto options=allowed(y,p)&allowed(y,q);
        assert(result.choices[j]==options);
        assert(result.has(j?PlusFive:Five)==bool(options));
        assert(result.has(j?PlusSix:Six)==bool(options&bit(y[30])));
    }
}

void exhaust(Text const& text) {
    std::array<std::set<Text>,3> exact;
    Text y=text;
    auto add=[&](unsigned d) {
        if (y[0]==y[25] && y[1]==y[31] && y[5]==y[13]) exact[d].insert(y);
    };
    add(0);
    for (unsigned i=0;i<32;++i) for (char a='A';a<='Z';++a) if (text[i]!=a) {
        y[i]=a;
        add(1);
        for (unsigned j=i+1;j<32;++j) for (char b='A';b<='Z';++b) if (text[j]!=b) {
            y[j]=b;
            add(2);
            y[j]=text[j];
        }
        y[i]=text[i];
    }
    for (unsigned d=0;d<3;++d) {
        atDistance(text,d,[&](Text const& s){ assert(exact[d].erase(s)==1); });
        assert(exact[d].empty());
    }
}
}

int main() {
    auto profiles=counts("data/solutions");
    Inventory check(profiles[1],profiles[2]);
    std::mt19937 rng(20261216);
    std::ifstream input("research/results/runs/assignments.tsv");
    Text line,pattern,x,y;
    std::getline(input,line);
    unsigned pad,n,count,o,number,same;
    unsigned checked=0;
    while (input>>pad>>n>>pattern>>count>>o>>number>>same>>x>>y) {
        if (!number) continue;
        assert(infer(y,x[5])==x);
        if (n==6) assert(y[30]==x[5]);
        auto r=check.check(y);
        assert(r.choices[pad]&bit(x[5]));
        if (checked%131==0) {
            compare(y,check,profiles[1],profiles[2]);
            for (unsigned t=0;t<32;++t) {
                Text change=y;
                change[t]=char('A'+rng()%26);
                compare(change,check,profiles[1],profiles[2]);
            }
        }
        if (checked==0) {
            exhaust(y);
            for (auto [i,j]:runs::inverse::pairs) {
                y[i]=y[i]=='Y'?'X':'Y';
                exhaust(y);
            }
        }
        ++checked;
    }
    assert(input.eof() && checked>1000);
}
