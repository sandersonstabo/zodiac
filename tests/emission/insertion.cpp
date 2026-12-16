#include "../../src/emission/insertion.hpp"
#include "../../src/emission/panel.hpp"
#include <cassert>
#include <iostream>

using namespace emission;

void compare(std::string const& cipher,routes::Order const& route,Kernel const& k,double noise,
             std::string const& tail={},routes::Order const& second={}) {
    Wheels w(noise);
    auto text=in_order(cipher,route);
    Observation data(text,in_order(tail,second));
    Sequence page(data,route,second);
    Insertion order(k,page,w);
    unsigned checked=0;
    for (unsigned ix=0;ix<linkage::cells(k.base,data.labels.size());++ix) {
        unsigned key=ix;
        std::string letters;
        Counts count{};
        for (unsigned j=0;j<data.labels.size();++j) {
            unsigned c=key%k.base;
            key/=k.base;
            letters+=char('A'+c);
            ++count[c];
        }
        auto plain=cipher+tail;
        for (char& x:plain) x=letters[data.labels.find(x)];
        Partial s;
        State reference(w,k.sizes,k.base);
        double conversion=1;
        for (unsigned j=0;j<data.path.size();++j) {
            if (j==data.boundary) reference.context=s.context=0;
            auto sign=data.path[j];
            unsigned c=letters[sign.id]-'A';
            double probs[26]{};
            double total=order.proposal(s,sign,j,probs);
            assert(total>=probs[c] && std::abs(total-std::accumulate(probs,probs+26,0.))<1.e-13);
            conversion*=probs[c]/k.row(reference,j<data.boundary?j:j-data.boundary)[c];
            if (conversion==0) break;
            order.record(s,sign,j,c);
            reference.context=(reference.context*k.base+c)%k.modulus;
        }
        if (count[0]>k.sizes[0] || count[1]>k.sizes[1] || count[2]>k.sizes[2]) {
            assert(conversion==0);
        } else {
            auto truth=std::exp(logScore(profiles({{cipher,plain.substr(0,cipher.size())},
                {tail,plain.substr(cipher.size())}},k.sizes),noise));
            assert(std::abs(conversion/truth-1)<1.e-10);
            ++checked;
        }
    }
    assert(checked>0);
}

int main() {
    linkage::Model m(3,2);
    m.probabilities[1]={.3,.5,.2};
    m.probabilities[2]={.05,.75,.2,.4,.2,.4,.6,.1,.3};
    m.validate();
    Kernel k(m,{2,3,4});
    for (double q:{.01,.33,.66,1.}) {
        auto p=routes::stride(5,1);
        do { compare("BABBZ",p,k,q); } while (std::next_permutation(p.begin(),p.end()));
        compare("HHQHFTQEG",routes::stride(9,4),k,q);
        compare("QRTAQQRAATTTATARRQQAAARTTTQQQTRR",routes::stride(32,13),k,q);
        compare("ZYXXZWAZZXKAR",routes::stride(13,5),k,q,
            "QRXAQQAAATTTATARRQQAAARTTTQQQTRR",routes::stride(32,13));
        compare("ABDE",routes::stride(4,3),k,q,"GXAD",routes::stride(4,3));
        compare("BBBAD",routes::stride(5,2),k,q,"CCCDDBA",routes::stride(7,3));
    }
    std::cout<<"Incremental weights match all legal keys and reject capacity violations\n";
}
