#include "../../src/emission/marginal.hpp"
#include <cassert>
#include <iostream>

using namespace emission;

linkage::Model reference(int degree) {
    linkage::Model p(3,degree);
    std::mt19937_64 rng(91237);
    for (auto& row:p.probabilities) for (size_t i=0;i<row.size();i+=3) {
        double sum=0;
        for (int k=0;k<3;++k) sum+=(row[i+k]=1+rng()%55);
        for (int k=0;k<3;++k) row[i+k]/=sum;
    }
    p.validate();
    return p;
}

Marginal enumerate(Factorization const& f,linkage::Model const& p,Spec const& s) {
    Marginal out;
    for (size_t ix=0;ix<linkage::cells(p.base,8);++ix) {
        auto x=ix;
        Counts counts{};
        Assignment a{};
        bool valid=true;
        for (unsigned j=0;j<8;++j) {
            auto c=a[j]=x%p.base;
            x/=p.base;
            valid&=++counts[c]<=s.capacity[c];
        }
        if (!valid) continue;
        std::string raw;
        for (char c:f.signs) raw+='A'+a[f.alphabet.find(c)];
        double prob=std::exp(logScore(profiles({{f.signs,raw}},s.capacity),s.error));
        for (unsigned j=0;j<raw.size();++j) {
            unsigned span=std::min(j+1,unsigned(p.degree)),id=0;
            for (unsigned k=j+1-span;k<=j;++k) id=id*p.base+(raw[k]-'A');
            prob*=p.probabilities[span][id];
        }
        out.mass+=prob;
        for (unsigned j=0;j<8;++j) out.scores[j][a[j]]+=prob;
        out.am[a[0]][a[4]]+=prob;
    }
    return out;
}

void verify(linkage::Model const& p,std::string core,std::string loose) {
    Factorization f(p,read_pattern("z13").symbols,core,loose);
    std::vector<Spec> settings={{"toy",{2,3,4},.16,Operation::reading},
        {"second",{4,1,3},.58,Operation::reading},{"iid",{3,5,2},1,Operation::integrated}};
    auto found=sum(f,settings);
    for (unsigned j=0;j<settings.size();++j) {
        auto exact=enumerate(f,p,settings[j]);
        auto tolerance=exact.mass*1e-12;
        assert(std::abs(exact.mass-found[j].mass)<tolerance);
        for (unsigned i=0;i<8;++i) for (unsigned c=0;c<3;++c)
            assert(std::abs(exact.scores[i][c]-found[j].scores[i][c])<tolerance);
        for (unsigned a=0;a<3;++a) for (unsigned b=0;b<3;++b)
            assert(std::abs(exact.am[a][b]-found[j].am[a][b])<tolerance);
    }
}

int main() {
    for (int span=1;span<=5;++span) {
        auto p=reference(span);
        if (span<=4) verify(p,"ANz0M","EK[");
        verify(p,"ANz0MK","E[");
    }
    std::cout<<"Direct total and letter weights verified for two and three omitted signs\n";
}
