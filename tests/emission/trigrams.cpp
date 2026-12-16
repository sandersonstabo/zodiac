#include "../../src/emission/trigrams.hpp"
#include <cassert>
#include <iostream>

using namespace emission;

void exhaustive(unsigned span,std::string const& cue) {
    linkage::Model p(2,span);
    for (auto& table:p.probabilities) for (unsigned j=0;j<table.size();j+=2) {
        table[j]=(1+j%7)/9.;
        table[j+1]=1-table[j];
    }
    p.validate();
    Tokens words;
    for (unsigned i=0;i<8;++i) words.push_back({char('A'+(i>>2)),char('A'+(i>>1&1)),char('A'+(i&1))});
    auto calculated=Bridge(p,words).prior(cue);
    std::array<double,64> expected{};
    std::array<std::array<double,4>,64> joint{};
    auto cipher=read_pattern("z13").symbols;
    Factorization f(p,cipher,"ANz0MK","E[",cue);
    Counts sizes{5,4};
    WheelTable wheels(f,sizes,.37);
    for (unsigned ix=0;ix<8192;++ix) {
        std::string word;
        for (int k=12;k>=0;--k) word+=char('A'+(ix>>k&1));
        auto all=cue+word;
        double v=1.;
        for (unsigned j=cue.size();j<all.size();++j) {
            unsigned length=std::min(j+1,span),code=0;
            for (unsigned k=j+1-length;k<=j;++k) code=2*code+(all[k]-'A');
            v*=p.probabilities[length][code];
        }
        unsigned pair=((ix>>7)&7)*8+(ix&7);
        expected[pair]+=v;
        bool valid=true;
        Counts used{};
        for (unsigned j=0;j<word.size();++j) {
            unsigned i=cipher.find(cipher[j]);
            valid&=word[j]==word[i];
            if (i==j) valid&=++used[word[j]-'A']<=sizes[word[j]-'A'];
        }
        if (!valid) continue;
        double score=std::exp(logScore(profiles({{cipher,word}},sizes),.37));
        joint[pair][(word[1]-'A')*2+word[9]-'A']+=v*score;
    }
    for (unsigned j=0;j<64;++j) {
        assert(std::abs(calculated[j]/expected[j]-1)<1.e-12);
        FixedPair pair(words[j/8],words[j%8]);
        Completions found(pair,f.evaluate(pair.key),wheels);
        for (unsigned c=0;c<4;++c)
            assert(std::abs(found.weight[c/2][c%2]-joint[j][c])<expected[j]*1.e-13);
    }
}

int main() {
    for (unsigned k=1;k<=5;++k) for (auto cue:{"","B","ABAAB"}) exhaustive(k,cue);
    std::cout<<"Forward bridge and each corresponding two-sign completion checked against every binary message\n";
}
