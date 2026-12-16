#include "../../src/diagonal/controls.hpp"
#include "../../src/diagonal/hits.hpp"
#include <cassert>
#include <random>

unsigned reference(std::string_view signs,std::string_view letters) {
    std::map<char,std::map<char,unsigned>> values;
    for (size_t i=0;i<letters.size();++i) if (letters[i]!='?') ++values[signs[i]][letters[i]];
    unsigned n=0;
    for (auto const& [c,frequencies]:values) {
        unsigned hi=0,count=0;
        for (auto [a,v]:frequencies) {
            hi=std::max(hi,v);
            count+=v;
        }
        n+=count-hi;
    }
    return n;
}

int main() {
    using namespace diagonal;
    std::mt19937 rng(213540);
    auto x=read_pattern("z13").symbols,y=read_pattern("z32").symbols;
    verify();
    auto alternatives=orders();
    for (auto const& rule:alternatives) {
        assert(rule.rank.size()==32);
        for (unsigned i=0;i<32;++i) assert(rule.order[rule.rank[i]]==i);
        if (rule.family=="projection") {
            Order expected;
            for (unsigned col=0;col<17;++col) {
                unsigned top=(9*rule.step*col)%17;
                expected.push_back(top);
                unsigned low=(top+rule.step)%17;
                if (low<15) expected.push_back(17+low);
            }
            assert(rule.order==expected);
        }
        for (unsigned round=0;round<30;++round) {
            auto sample=routes::stride(32,1);
            std::shuffle(sample.begin(),sample.end(),rng);
            Sites sites;
            std::copy_n(sample.begin(),5,sites.begin());
            auto size=span(sites,rule.rank);
            unsigned min=32;
            for (unsigned j=0;j<32;++j) {
                unsigned lo=32,hi=0;
                for (auto k:sites) {
                    unsigned pos=(std::ranges::find(rule.order,k)-rule.order.begin()+j)%32;
                    lo=std::min(lo,pos);
                    hi=std::max(hi,pos);
                }
                if (!j) assert(hi-lo+1==size.linear);
                min=std::min(min,hi-lo+1);
            }
            assert(size.circular==min);
        }
    }
    for (auto const& t:trials()) {
        auto a=in_order(x,t.shortRoute),b=in_order(y,t.longRoute);
        Strings left={"???NOT????MAN"},right;
        auto word=[&](unsigned n) {
            std::string text(n,'A');
            for (auto& c:text) c='A'+rng()%4;
            return text;
        };
        for (unsigned i=0;i<9;++i) {
            left.insert(word(13));
            right.insert(word(32));
        }
        Pool u("x",a,left),v("y",b,right);
        Joint result=combine(u,v);
        Spectrum actual{};
        for (auto const& l:left) for (auto const& r:right) {
            auto cost=reference(a+b,l+r);
            if (l.find('?')==l.npos) assert(price(a,b,l,r)==cost);
            assert(cost==repairs(Format(a).evaluate(l),Format(b).evaluate(r)));
            ++actual.at(cost);
        }
        for (unsigned i=0;i<=2;++i) assert(result.histogram[i]==actual[i]);
        unsigned low=0;
        while (!actual.at(low)) ++low;
        assert(low==result.minimum && actual.at(low)==result.ties);
    }
}
