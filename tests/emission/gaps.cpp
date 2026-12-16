#include "../../src/emission/gaps.hpp"

#include <cassert>
#include <set>

namespace {
using namespace emission;
using namespace emission::gaps;
using Index=std::pair<unsigned,unsigned>;
using Order=std::array<int,5>;

std::string names(View text) {
    std::set<char> symbols(text.begin(),text.end());
    return Text(symbols.begin(),symbols.end());
}

std::map<Index,std::vector<Order>> enumerated(std::string const& code) {
    auto message=read_solution(code);
    std::map<Index,std::vector<Order>> output;
    auto all=message.window(0,message.size());
    for (int i=0;i+13<=int(message.size());++i) {
        std::map<char,char> first;
        Text x;
        for (int j=i;j<i+13;++j)
            x+=first.try_emplace(all.literal[j],all.cipher[j]).first->second;
        for (int j=0;j+32<=int(message.size());++j) {
            if (j<i+13 && i<j+32) continue;
            View y=View(all.cipher).substr(j,32);
            for (int b=0;b<28;++b) {
                if (x.find(y[b])!=x.npos || x.find(y[b+2])!=x.npos || x.find(y[b+4])!=x.npos) continue;
                for (int a=0;a<9;++a) {
                    if (x[a+1]!=y[b+1] || x[a+3]!=y[b+3]) continue;
                    if (names(x.substr(a,5)).size()!=5 || names(y.substr(b,5)).size()!=5) continue;
                    int u=int(names(x).size()),v=int(names(y).size());
                    int r=std::abs(u+v-int(names(x+Text(y)).size())-5);
                    Order w{std::abs(8-u)+std::abs(29-v)+r,r,a+std::abs(25-b),i+1,j+1};
                    output[{i+a,j+b}].push_back(w);
                }
            }
        }
    }
    return output;
}

void selected() {
    for (auto code:{"z408","z340"}) {
        auto expected=enumerated(code);
        auto message=read_solution(code);
        auto all=message.window(0,message.size());
        for (auto const& site:known(code)) {
            auto const& r=site.pair;
            unsigned x=r.start+site.a-1,y=r.finish+site.b-1;
            auto const& order=expected.at({x,y});
            assert(site.candidates==order.size());
            auto best=*std::min_element(order.begin(),order.end());
            assert(r.start==unsigned(best[3]) && r.finish==unsigned(best[4]));
            assert(site.left()==all.literal.substr(x,5));
            assert(site.right()==all.literal.substr(y,5));
            assert(site.possible(inventory(code)));
            assert(r.y==all.cipher.substr(r.finish-1,32));
            std::array<bool,26> used{};
            for (size_t i=0;i<r.first.size();++i) {
                unsigned n=r.first[i]-'A';
                if (!used[n]) assert(r.x[i]==all.cipher[r.start-1+i]);
                for (size_t j=0;j<i;++j) assert((r.first[i]==r.first[j])==(r.x[i]==r.x[j]));
                used[n]=true;
            }
            expected.erase({x,y});
        }
        assert(expected.empty());
    }
}

void reference() {
    std::mt19937 gen(1170063);
    Events sample;
    std::array<double,16> test{};
    std::vector<Text> words{"OFTHE","ONTHE","INTHE","AAAAA","ONTHE","OTTHE","ECAUS","MRSTY","EMOAT"};
    auto usual=[](Text const& t){return t=="OFTHE" || t=="ONTHE" || t=="INTHE";};
    for (size_t i=0;i<10000;++i) {
        Text a=words[gen()%words.size()],b=words[gen()%words.size()];
        assert(a==decode(encode(a)));
        double p=1.e-4;
        sample.record(encode(a),encode(b),encode("ECAUS"),encode("EMOAT"),p);
        std::array expected{a==b,a[0]==b[0],a[2]==b[2],a[4]==b[4],
            a=="OFTHE" && b=="OFTHE",a=="ONTHE" && b=="ONTHE",a=="INTHE" && b=="INTHE",
            a=="OFTHE" || b=="OFTHE",usual(a)||usual(b),
            a=="ECAUS",b=="EMOAT",a=="ECAUS" && b=="EMOAT",
            a=="OFTHE",b=="OFTHE",usual(a),usual(b)};
        for (size_t j=0;j<test.size();++j) if (expected[j]) test[j]+=p;
    }
    sample.verify();
    assert(sample.mass==test);
    Events second;
    second.record(encode("OFTHE"),encode("OFTHE"),missing,missing,1);
    second.log=-10;
    assert(leading({sample,second},1).front()==encode("ONTHE"));
    second.log=1;
    assert(leading({sample,second},1).front()==encode("OFTHE"));
}
}

int main() {
    selected();
    reference();
}
