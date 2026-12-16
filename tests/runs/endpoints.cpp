#include "../../src/runs/endpoints.hpp"
#include <random>

using namespace runs::endpoints;

int distance(const std::string& text,const Positions& x,const Pairing& p) {
    int k=0;
    for(int i=0;i<6;++i) if(i<p[i] && text[x[i]]!=text[x[p[i]]]) ++k;
    return k;
}

Counts brute(const std::array<std::vector<std::string>,3>& sets,const Positions& x,const Pairing& p) {
    Counts seen{};
    for(auto s:sets[0]) {
        bool good=false;
        for(int j=0;j<32 && !good;++j) {
            for(char a='A';a<='D';++a) {
                s.insert(j,1,a);
                good|=distance(s,x,p)==0;
                s.erase(j,1);
            }
        }
        seen[1]+=good;
    }
    for(auto s:sets[1]) {
        const int d=distance(s,x,p);
        seen[0]+=d==0;
        bool good=d<2;
        for(int j=0;j<31 && !good;++j) {
            std::swap(s[j],s[j+1]);
            good=distance(s,x,p)==0;
            std::swap(s[j],s[j+1]);
        }
        seen[2]+=good;
        seen[5]+=good && d>=2;
    }
    for(const auto& s:sets[2]) {
        bool good=false;
        for(int j=0;j<33 && !good;++j) good=distance(s.substr(0,j)+s.substr(j+1),x,p)==0;
        seen[3]+=good;
    }
    seen[4]=seen[1]+seen[2]+seen[3];
    return seen;
}

int main() {
    std::array<std::vector<std::string>,3> sets;
    std::mt19937 rng(568540);
    for(int i=0;i<3;++i) for(int j=0;j<521+i;++j) {
        std::string s(31+i,'A');
        for(char& c:s) c+=rng()%4;
        sets[i].push_back(s);
    }
    Search search(sets);
    for(auto p:pairings()) {
        for(auto x:std::array<Positions,6>{{target,{0,1,2,3,4,5},{26,27,28,29,30,31},
                                           {0,5,10,15,20,25},{3,4,10,11,12,29},{0,8,9,12,30,31}}}) {
            assert(search(x,p)==brute(sets,x,p));
        }
    }
}
