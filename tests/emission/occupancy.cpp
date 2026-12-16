#include "../../src/emission/occupancy.hpp"
#include <cassert>
#include <functional>

using namespace emission;

void near(double a,double b) {
    assert(std::abs(a-b)<1.e-11);
}

Shape explicitPaths(unsigned m,unsigned t,double error) {
    Shape result;
    std::array<unsigned,limit> counts{};
    std::function<void(unsigned,unsigned,double)> walk=[&](unsigned left,unsigned prev,double mass) {
        if (left==0) {
            unsigned seen=m-std::count(counts.begin(),counts.begin()+m,0);
            unsigned two=std::count(counts.begin(),counts.end(),2),three=std::count(counts.begin(),counts.end(),3);
            result.distinct[seen]+=mass;
            if (*std::max_element(counts.begin(),counts.end())<=3 && two<4 && three<2)
                result.small[two+4*three]+=mass;
            return;
        }
        for (unsigned j=0;j<m;++j) {
            double p=left==t?1./m:error/m+(j==(prev+1)%m?1-error:0);
            ++counts[j];
            walk(left-1,j,p*mass);
            --counts[j];
        }
    };
    walk(t,0,1);
    return result;
}

int main() {
    for (auto error:{.0,.33,.85,1.}) for (unsigned m=1;m<=4;++m) {
        auto grid=occupations(m,error);
        for (unsigned t=1;t<=7;++t) {
            auto truth=explicitPaths(m,t,error);
            for (unsigned j=0;j<9;++j) near(grid[t].distinct[j],truth.distinct[j]);
            for (unsigned j=0;j<8;++j) near(grid[t].small[j],truth.small[j]);
        }
    }
    Occupancy wheels(.33);
    Counts capacity;
    capacity.fill(2);
    auto key=[&](std::string const& text) {
        CountsOfUses words;
        for (auto c:text) words.enter(c-'A');
        return words.signature(capacity);
    };
    auto k=key("AAABBCCDDEFGH");
    assert(k==key("ABBCDDDEEFFGH"));
    for (auto q:{0.,.125,.5,1.}) {
        double pair=q+(1-q)*.165,triple=q+(1-q)*.165*.165;
        auto a=wheels.evaluate(k,q);
        near(a.profile,triple*pair*pair*pair);
        near(a.eight,a.profile);
        auto b=wheels.evaluate(key("AAAABBCCDEFGH"),q);
        near(b.profile,0);
        near(b.eight,(q+(1-q)*std::pow(.165,3))*pair*pair);
    }
    auto one=wheels.evaluate(key("AAABBBCCDEFGH"),1);
    near(one.eight,1);
    near(one.profile,0);
    auto few=wheels.evaluate(key("ABCDEFGHIJKLM"),.5);
    near(few.eight,0);
    near(few.profile,0);
}
