#include "../../src/emission/forward.hpp"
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

unsigned distance(std::string_view text,std::string_view goal) {
    return (text[0]!=goal[0])+(text[1]!=goal[1])+(text[2]!=goal[2]);
}

double languageWeight(std::string const& all,unsigned start,linkage::Model const& p) {
    double prob=1;
    for (unsigned j=start;j<all.size();++j) {
        unsigned span=std::min(j+1,unsigned(p.degree)),id=0;
        for (unsigned k=j+1-span;k<=j;++k) id=id*p.base+(all[k]-'A');
        prob*=p.probabilities[span][id];
    }
    return prob;
}

void verifyPrior(int degree,std::string const& cue) {
    linkage::Model p(2,degree);
    for (auto& row:p.probabilities) for (size_t i=0;i<row.size();i+=2) {
        row[i]=(1+i%11)/12.;
        row[i+1]=1-row[i];
    }
    p.validate();
    Anchors a{"ABA","BAA"};
    auto found=accumulated(p,cue,a);
    Distances exact{};
    for (size_t i=0;i<8192;++i) {
        std::string letters;
        for (unsigned j=0;j<13;++j) letters+=char('A'+(1&(i>>j)));
        auto d=distance(letters.substr(3,3),a.first),e=distance(letters.substr(10),a.last);
        exact[d][e]+=languageWeight(cue+letters,cue.size(),p);
    }
    for (unsigned i=0;i<4;++i) for (unsigned j=0;j<4;++j) assert(std::abs(found[i][j]-exact[i][j])<1.e-12);
}

Marginal enumerate(Factorization const& f,linkage::Model const& p,Spec const& s,std::string const& cue) {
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
        prob*=languageWeight(cue+raw,cue.size(),p);
        out.distance[distance(raw.substr(3,3),f.anchors.first)][distance(raw.substr(10),f.anchors.last)]+=prob;
        out.mass+=prob;
        for (unsigned j=0;j<8;++j) out.scores[j][a[j]]+=prob;
        out.am[a[0]][a[4]]+=prob;
    }
    return out;
}

void verify(linkage::Model const& p,std::string core,std::string loose,std::string const& cue) {
    Factorization f(p,read_pattern("z13").symbols,core,loose,cue,{"BAC","CBB"});
    std::vector<Spec> settings={{"toy",{2,3,4},.16,Operation::reading},
        {"second",{4,1,3},.58,Operation::reading},{"iid",{3,5,2},1,Operation::integrated}};
    auto found=sum(f,settings);
    for (unsigned j=0;j<settings.size();++j) {
        auto exact=enumerate(f,p,settings[j],cue);
        auto tolerance=exact.mass*1e-12;
        assert(std::abs(exact.mass-found[j].mass)<tolerance);
        for (unsigned a=0;a<4;++a) for (unsigned b=0;b<4;++b)
            assert(std::abs(exact.distance[a][b]-found[j].distance[a][b])<tolerance);
        for (unsigned i=0;i<8;++i) for (unsigned c=0;c<3;++c)
            assert(std::abs(exact.scores[i][c]-found[j].scores[i][c])<tolerance);
        for (unsigned a=0;a<3;++a) for (unsigned b=0;b<3;++b)
            assert(std::abs(exact.am[a][b]-found[j].am[a][b])<tolerance);
    }
}

int main() {
    for (int span=1;span<=5;++span) {
        auto p=reference(span);
        for (auto cue:{"","B","ABBAAA"}) {
            verifyPrior(span,cue);
            if (span<=4) verify(p,"ANz0M","EK[",cue);
            verify(p,"ANz0MK","E[",cue);
        }
    }
    std::cout<<"Direct total and letter weights verified for two and three omitted signs\n";
}
