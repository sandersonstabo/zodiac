#include "../../src/attestation/visible.hpp"
#include <cassert>

using namespace attestation::visible;

int main() {
    std::string signs="ABCDEFEGEHCAG", known="ABCDDEFD";
    auto truth=signs;
    for (auto& c:truth) c=known[c-'A'];
    auto cases=selections(signs,truth);
    std::set<std::string> actual,expected;
    for (auto& c:cases) actual.insert(c.text);
    for (unsigned mask=0;mask<256;++mask) {
        std::string s=truth;
        std::multiset<int> counts;
        for (char x='A';x<='H';++x) if (mask&(1u<<(x-'A'))) {
            counts.insert(std::ranges::count(signs,x));
            for (size_t j=0;j<width;++j) if (signs[j]==x) s[j]='?';
        }
        if (counts==std::multiset<int>{1,2,3}) expected.insert(s);
    }
    assert(actual==expected && cases.size()==expected.size());

    Puzzle q(signs,"AB?D???F?D?AF");
    assert(q.known=="ABDFD");
    auto names=q.alternatives();
    std::set<std::string> permutations;
    for (auto a:q.known) for (auto b:q.known) for (auto c:q.known) for (auto d:q.known) for (auto e:q.known) {
        std::string candidate{a,b,c,d,e};
        if (std::ranges::is_permutation(candidate,q.known))
            permutations.insert(candidate);
    }
    assert(std::ranges::equal(names,permutations));
    std::set<std::string> result;
    q.enumerate(q.known,[&](View text){
        result.emplace(text);
        for (size_t i=0;i<width;++i) {
            assert(text[i]==text[signs.find(signs[i])]);
            assert(q.text[i]=='?' || q.text[i]==text[i]);
        }
    });
    assert(result.size()==26*26*26);
    assert(result.contains(truth));
    assert(result.contains("ABADAAAFADAAF"));
    auto en=language::Model({"ABACADABA","ADABAD"});
    auto au=language::Model({"BABBABA"});
    auto pe=language::Model({"ABBCCC","ABCDE"});
    language::Mixture model{en,au,pe};
    double mass=0;
    for (auto& u:result) {
        auto score=model.score(u,u.size());
        auto w=weight(model,u);
        assert(std::abs(score.english-std::log(w[0]))<1e-10);
        assert(std::abs(score.author-std::log(w[1]))<1e-10);
        assert(std::abs(score.peer-std::log(w[2]))<1e-10);
        mass+=std::exp(score.author);
    }
    attestation::Dictionary dict;
    dict.add(truth,{3,2,1});
    auto r=evaluateCase(q,model,dict,truth);
    assert(std::abs(mass-r.mass[1])<mass*1e-10);
    assert(r.ranks[0].literal==1 && r.ranks[0].winner==truth && r.ranks[0].admitted==26);
    assert(r.ranks[2].current.cost==1);
    assert(r.trials==permutations.size());
    assert(r.ranks[5].lower==static_cast<size_t>(std::ranges::count_if(result,[&](View x) {
        return weight(model,x)[1]>weight(model,truth)[1];
    })));
}
