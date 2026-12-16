#include "../../src/fills/sequence.hpp"
#include <cassert>
#include <cmath>

using namespace phrasing;

double exact(Chain const& chain, Id u, std::string_view word, Id anchor) {
    if (word.empty()) return chain.follow(u,anchor);
    double out=0;
    for (size_t i=1;i<=word.size();++i) {
        auto v=shortId(word.substr(0,i));
        if (chain.prob(v)) out+=chain.follow(u,v)*exact(chain,v,word.substr(i),anchor);
    }
    return out;
}

void close(double a,double b) {
    assert(std::abs(a-b)<=1.e-12*std::max(a,b)+1.e-28);
}

int main() {
    Text t;
    t.append("AB B A AB ABCD B A A A BA A ABA BAB AB",false);
    t.append("B AB AA AB A A BA",true);
    for (char c='A';c<='Z';++c) t.append(std::string(1,c),false);
    Chain chain(t,.25);
    auto id=shortId("AB"),cue=shortId("B");
    double mass=.75*3/40+.25*2/7;
    close(chain.prob(id),mass);
    double b=.75*3/40+.25*1/7;
    close(chain.follow(id,cue),.25*b+.75*(.75/40)/mass);
    auto left=predict(chain,{cue,id,true},"ABA",1);
    auto right=predict(chain,{id,cue,false},"BABA",3);
    for (unsigned a=0;a<4;++a) for (unsigned r=0;r<4;++r) {
        std::string both="ABABABA";
        both[1]=static_cast<char>('A'+a);
        both[6]=static_cast<char>('A'+r);
        for (auto c:{1u,2u}) {
            auto score=[&] {
                return exact(chain,c==2 ? cue : 0,both.substr(0,3),id) *
                       exact(chain,id,both.substr(3),cue);
            };
            close(joint(left,right,a,r,c,false),score());
            double edited=0;
            for (auto& ch:both) {
                auto old=ch;
                for (char q='A';q<='Z';++q) if (old!=q) {
                    ch=q;
                    edited+=score();
                }
                ch=old;
            }
            close(joint(left,right,a,r,c,true),.7*score()+.3/175*edited);
        }
    }
}
