#include "../../src/intervals/rank.hpp"
#include <cassert>

using namespace intervals;

unsigned brute(unsigned a,unsigned b,const Sites& sites) {
    unsigned least=5;
    for (unsigned r=0;r+a<=32;++r) for (unsigned i=0;i+b<=32;++i) {
        if (i+b>r && r+a>i) continue;
        unsigned k=0;
        for (unsigned p:sites) k+=(r<=p&&p<r+a)||(i<=p&&p<i+b);
        least=std::min(least,k);
    }
    return least;
}

void compare(const std::vector<Point>& data) {
    unsigned n=data.size();
    std::vector<unsigned> d(n),r(n),dist(n+1);
    Rank index(data,dist);
    for (unsigned j=0;j<n;++j) {
        for (auto z:data) d[j]+=z.atLeast(data[j]);
        assert(index.d(data[j])==d[j]);
    }
    for (unsigned j=0;j<n;++j) {
        for (auto z:d) r[j]+=z<=d[j];
        assert(index.r(data[j])==r[j]);
    }
}

int main() {
    auto z=read_pattern("z32").symbols;
    auto truth=recorded(read_pattern("z13").symbols,z);
    Matches trial(truth.large);
    Freedom check;
    std::vector<Sites> fixed;
    siteSets([&](Sites s) {
        if (mask(s)&mask(truth.large)) return;
        assert(trial.score(s)[0]==check.freeUnits({{},truth.large,s}));
        if (member(s,z,Pool::fixed)) fixed.push_back(s);
    });
    Random gen(87414);
    for (unsigned a=8;a<=13;++a) for (unsigned b=7;b<=12;++b) {
        Layers block(a,b);
        std::vector<Point> samples;
        unsigned mode=gen()%8,dir=gen()%4;
        for (auto& x:fixed) {
            unsigned m=block.minimum(x);
            assert(brute(a,b,x)==m);
            Point p{m,trial.score(x)[mode]};
            samples.push_back(p.orient(dir));
        }
        compare(samples);
    }
    compare({{0,1},{0,1},{0,2},{1,0},{1,0},{1,0},{5,420}});
}
