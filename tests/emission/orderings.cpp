#include "../../src/emission/ordering.hpp"
#include <cassert>
#include <set>

using namespace emission;
using namespace emission::ordering;

void check(Tail tail) {
    constexpr unsigned b=9;
    Stream rng(6189);
    linkage::Model model(b,5);
    for (unsigned i=1;i<=5;++i) {
        auto& v=model.probabilities[i];
        for (unsigned j=0;j<v.size();j+=b) {
            double sum=0;
            for (unsigned k=0;k<b;++k) sum+=v[j+k]=rng.unit()+.05;
            for (unsigned k=0;k<b;++k) v[j+k]/=sum;
        }
    }
    LetterTensor t(model,tail);
    auto prior=t.table();
    auto mixed=symmetrize(b,prior);
    std::array<double,512> blocks{};
    std::vector<double> actual(prior.size()),selected(actual.size()),middle(actual.size());
    Availability mult{};
    for (unsigned i=0;i<b;++i) mult[i]=double(i)/8;
    std::string alphabet="ABCDEFGHI";
    do {
        auto const& s=alphabet;
        unsigned mask=0,index=0;
        for (auto i:{7,0,6,1,3}) {
            mask|=1u<<(s[i]-'A');
            index=index*b+s[i]-'A';
        }
        std::string plaintext;
        for (auto i:{0,1,2,3,4,5,4,6,4,7,2,0,6}) plaintext+=s[i];
        if (tail==Tail::exchanged) std::swap(plaintext[9],plaintext[10]);
        auto w=languageWeight(model,plaintext);
        blocks[mask]+=w;
        w*=mult[s[2]-'A']*mult[s[4]-'A']*mult[s[5]-'A'];
        actual[index]+=w;
        if (s[2]=='D') middle[index]+=w;
        if (plaintext.starts_with("ABDCE")) selected[index]+=w;
    } while (std::next_permutation(alphabet.begin(),alphabet.end()));
    auto same=[](double a,double b) {assert(std::abs(a-b)<=2.e-12*b);};
    for (unsigned j=0;j<mixed.size();++j) {
        auto key=decode(b,j);
        unsigned mask=0;
        for (auto v:key) mask|=1u<<v;
        same(mixed[j],blocks[mask]/120);
        if (!mixed[j]) continue;
        same(prefix(t,key,mult,{0,1,3,2,4}),selected[j]);
        same(slice(t,key,mult,3,0,b),middle[j]);
    }
    auto all=orders();
    std::set<Shared> check;
    Shared values{3,7,1,2,6};
    double total=0;
    for (auto const& order:all) {
        auto key=order.assign(values);
        assert(check.insert(key).second);
        for (unsigned i=0;i<5;++i) assert(key[std::string_view("[AMEz").find(order.name[i])]==values[i]);
        total+=t.integrate(key,mult);
    }
    double direct=0;
    std::sort(values.begin(),values.end());
    do direct+=actual[number(b,values)]; while (std::next_permutation(values.begin(),values.end()));
    same(total,direct);
    Strata batch(100,421);
    auto a=batch.sample(.25),c=batch.sample(.5),d=batch.sample(.25);
    batch.verify();
    assert(a==.25 && c==.5 && d==.25);
}

int main() {
    check(Tail::printed);
    check(Tail::exchanged);
}
