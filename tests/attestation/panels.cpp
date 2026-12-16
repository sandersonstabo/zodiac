#include "../../src/attestation/panels.hpp"
#include <cassert>
#include <map>
#include <set>

using namespace attestation::panels;

bool feasible(std::set<char> const& codes,View x,View y) {
    auto read=[&](View row){
        std::string v;
        for (auto c:row) if (codes.contains(c)) v+=c;
        return v;
    };
    std::string symbols(codes.begin(),codes.end());
    auto a=read(x),b=read(y);
    do {
        std::string wrap=symbols;
        while (wrap.size()<=std::max(a.size(),b.size())) wrap+=symbols;
        wrap+=symbols;
        if (wrap.find(a)!=View::npos && wrap.find(b)!=View::npos) return true;
    } while (std::next_permutation(symbols.begin(),symbols.end()));
    return false;
}

Ledger direct(Panel const& panel,std::string x,std::string shortX,std::string u) {
    Ledger h;
    std::set<char> choices{'~'};
    choices.insert(x.begin(),x.end());
    choices.insert(u.begin(),u.end());
    auto attempt=[&](std::string v,Edit kind,unsigned site,char glyph){
        if (u==v && kind!=Edit::Same) return;
        auto const& terms=panel.pool[v.size()+1-u.size()].words;
        for (size_t j=0;j<terms.size();++j) {
            std::map<char,char> assignments;
            std::map<char,std::set<char>> groups;
            bool valid=true;
            for (size_t i=0;i<v.size();++i) {
                char a=terms[j][i];
                auto [p,fresh]=assignments.emplace(v[i],a);
                if (p->second!=a) valid=false;
                groups[a].insert(v[i]);
            }
            if (!valid) continue;
            ++h.functional;
            auto ok=[&](View r){
                for (auto const& [a,s]:groups) if (!feasible(s,r,v)) return false;
                return true;
            };
            if (ok("")) h.entries.push_back({j,kind,site,glyph,ok(x),ok(shortX)});
        }
    };
    attempt(u,Edit::Same,0,'-');
    for (unsigned i=0;i<=u.size();++i) {
        for (char c:choices) {
            attempt(u.substr(0,i)+c+u.substr(i),Edit::Insert,i+1,c);
            if (i<u.size()) attempt(u.substr(0,i)+c+u.substr(i+1),Edit::Replace,i+1,c);
        }
        if (i==u.size()) continue;
        attempt(u.substr(0,i)+u.substr(i+1),Edit::Drop,i+1,'-');
        if (i+1<u.size()) attempt(u.substr(0,i)+u[i+1]+u[i]+u.substr(i+2),Edit::Swap,i+1,'-');
    }
    return h;
}

int main() {
    Panel p(5);
    for (size_t n=4;n<=6;++n) {
        for (unsigned m=0;m<(1u<<n);++m) {
            std::string text;
            for (size_t i=0;i<n;++i) text+=m&(1u<<i)?'R':'S';
            p.add(text);
        }
        p.add(std::string(n,'Z'));
    }
    p.index();
    for (std::string u:{"ABABA","AABCC","CABDA","ABCDE","AAAAA","AABBB"}) {
        auto a=direct(p,"PAABP","BPAAP",u);
        auto b=p.evaluate("PAABP","BPAAP",u);
        std::ranges::sort(a.entries);
        std::ranges::sort(b.entries);
        assert(a.functional==b.functional && a.entries==b.entries);
    }
}
