#include "../../src/fills/channel.hpp"
#include <cassert>
#include <functional>
#include <map>

using namespace fills;
using Forms=std::map<std::string,double>;

Forms original(Forms const& probabilities, size_t n, Boundary b) {
    double average=0;
    for (auto const& [word,p]:probabilities) average+=p*word.size();
    Forms source;
    std::function<void(std::string,double)> extend = [&](std::string text,double mass) {
        if (text.size()>=n) {
            if (b==Fragment || text.size()==n) source[text.substr(0,n)]+=mass;
            return;
        }
        for (auto const& [word,p]:probabilities)
            for (size_t j=0;j<((text.empty() && b==Fragment) ? word.size() : 1);++j)
                extend(text+word.substr(j),mass*p);
    };
    extend("",1);
    double total=0;
    for (auto const& [_,mass]:source) total+=mass;
    if (b==Fragment) assert(std::abs(total-average)<1e-12);
    for (auto& [_,mass]:source) mass/=total;
    return source;
}

void compare(Lexicon const& model, Forms const& probabilities, size_t n, Boundary b) {
    std::map<std::string,std::array<double,Count>> oracle;
    for (auto const& [s,p]:original(probabilities,n,b)) {
        oracle[s][Literal]+=p;
        for (size_t i=0;i<n;++i) {
            auto t=s;
            if (i) {
                std::swap(t[i],t[i-1]);
                oracle[t][Swap]+=p/(n-1);
                t=s;
            }
            for (char c='A';c<='Z';++c) if (s[i]!=c) {
                t[i]=c;
                oracle[t][Replace]+=p/(25*n);
            }
        }
    }
    for (auto const& [s,p]:original(probabilities,n-1,b))
        for (size_t i=0;i<n;++i)
            for (char c='A';c<='Z';++c)
                oracle[s.substr(0,i)+c+s.substr(i)][Add]+=p/(26*n);
    for (auto const& [s,p]:original(probabilities,n+1,b))
        for (size_t i=0;i<=n;++i)
            oracle[s.substr(0,i)+s.substr(i+1)][Omit]+=p/(n+1);
    oracle[std::string(n,'Z')];
    std::array<double,Count> total{};
    for (auto const& [text,expected]:oracle) {
        auto actual=model.score(text);
        for (unsigned q=0;q<Count;++q) {
            total[q]+=actual[q][b];
            assert(std::abs(expected[q]-actual[q][b])<1e-13);
        }
    }
    for (double mass:total) assert(std::abs(1-mass)<1e-12);
}

int main() {
    for (size_t n=2;n<=6;++n) {
        Lexicon model(n,{{"A",2},{"AB",3},{"BAAB",4},{"AAABAABAB",1}});
        for (Boundary b:{Fragment,Phrase})
            compare(model,{{"A",.2},{"AB",.3},{"BAAB",.4},{"AAABAABAB",.1}},n,b);
        model.blend({{"AB",1},{"BBA",4}},.25);
        for (Boundary b:{Fragment,Phrase})
            compare(model,{{"A",.15},{"AB",.275},{"BAAB",.3},{"AAABAABAB",.075},{"BBA",.2}},n,b);
    }
}
