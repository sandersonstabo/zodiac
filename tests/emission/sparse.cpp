#include "../../src/emission/sparse.hpp"
#include <cassert>
#include <iostream>

using namespace emission;

void simple(unsigned free) {
    linkage::Model model(8,3);
    for (auto& weights:model.probabilities) for (unsigned i=0;i<weights.size();i+=8) {
        double total=0;
        for (unsigned j=0;j<8;++j) total+=(weights[i+j]=1+(13*i+j)%19);
        for (unsigned j=0;j<8;++j) weights[i+j]/=total;
    }
    model.validate();
    auto signs=read_pattern("z13").symbols;
    Factorization f(model,signs,free==2?"ANz0MK":"ANz0M",free==2?"E[":"EK[","",{"ABC","DEA"});
    auto sums=marginalize(f,{WheelTable(f,{4,1,5,7,4,4,3,5},.33,1)});
    std::string permutation="ABCDEFGH";
    double truth=0;
    do {
        double p=1.;
        unsigned code=0;
        for (unsigned j=0;j<13;++j) {
            code=code*8+permutation[f.alphabet.find(signs[j])]-'A';
            p*=model.probabilities[std::min(j+1,3u)][code];
            code%=64;
        }
        truth+=p;
    } while (std::next_permutation(permutation.begin(),permutation.end()));
    assert(std::abs(truth/sums[0].mass-1)<1.e-11 && sums[0].distance[0][0]==0);
}

void mixture() {
    linkage::Model p(3,2);
    p.probabilities[1]={.4,.3,.3};
    p.probabilities[2]={.1,.5,.4,.4,.3,.3,.75,.15,.1};
    p.validate();
    auto signs=read_pattern("z13").symbols;
    Factorization f(p,signs,"ANz0M","EK[","",{"ABC","BCA"});
    Spec s{"toy",{3,5,4},.37,Operation::reading};
    auto result=SparseGrid(f,{s}).collect(f).front();
    std::array<double,7> check{};
    double integrated=0;
    for (unsigned ix=0;ix<6561;++ix) {
        size_t id=ix;
        std::array<unsigned,8> key{};
        std::array<unsigned,3> count{};
        for (auto& c:key) {
            c=id%3;
            id/=3;
            ++count[c];
        }
        std::array<std::string,3> paths;
        double prior=1;
        unsigned prev=0;
        for (unsigned j=0;j<signs.size();++j) {
            unsigned c=key[f.alphabet.find(signs[j])];
            prior*=p.probabilities[j==0?1:2][prev*3+c];
            paths[c]+=signs[j];
            prev=c;
        }
        for (unsigned mask=0;mask<8;++mask) {
            double weight=prior;
            for (unsigned c=0;c<3;++c) {
                if (mask>>c&1) weight*=count[c]<=1;
                else if (count[c]>s.capacity[c]) weight=0;
                else {
                    History h;
                    h.add(paths[c]);
                    weight*=Profile(s.capacity[c],h).likelihood(s.error);
                }
            }
            unsigned k=std::popcount(mask);
            integrated+=weight*factorial(k)*factorial(3-k)/factorial(4);
            for (unsigned j=0;j<knots.size();++j) {
                double q=knots[j]/8.;
                check[j]+=weight*std::pow(q,k)*std::pow(1-q,3-k);
            }
        }
    }
    for (unsigned j=0;j<7;++j) assert(std::abs(check[j]-result[j].mass)<1.e-10*check[0]);
    assert(std::abs(average(result,false).mass/integrated-1)<1.e-10);
}

int main() {
    simple(2);
    simple(3);
    mixture();
    std::cout<<"All injective toy keys and every subset of per-letter restrictions checked\n";
}
