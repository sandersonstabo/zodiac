#include "../../src/emission/echo.hpp"
#include <cassert>
#include <set>

using namespace emission;
using namespace emission::echo;

int main() {
    std::array<unsigned,2> pairs{},starts{};
    std::set<std::tuple<std::string,unsigned,bool,Source>> sites;
    for (auto const& code:{"z408","z340"}) {
        auto message=read_solution(code);
        for (auto const& m:solved(code)) {
            auto const& p=m.pair;
            assert(p.start+13<=p.finish || p.finish+32<=p.start);
            assert(message.window(p.start-1,13).literal==p.first);
            assert(message.window(p.finish-1,32).cipher==p.y);
            assert(m.shortText(m.source==Source::observed)==p.x);
            auto repeated=m.shortText(true);
            auto initial=m.shortText(false);
            unsigned top=m.base+!m.reverse;
            assert(repeated.substr(top,3)==p.y.substr(m.offset,3));
            assert(p.y.find(initial.substr(top,3))==p.y.npos);
            auto text=p.first;
            if (m.source==Source::invented) std::swap(text[m.index(0)],text[m.index(1)]);
            assert(text.substr(top,3)==p.second.substr(m.offset,3));
            unsigned j=m.source==Source::observed;
            pairs[j]+=m.candidates;
            ++starts[j];
            sites.emplace(code,p.start+m.base,m.reverse,m.source);
        }
    }
    assert(pairs[0]==993 && pairs[1]==6076);
    assert(starts[0]==42 && starts[1]==324);
    assert(sites.size()==64);
    auto target=examples("target",1).at(0);
    std::set<std::string> generated;
    for (auto const& m:layouts()) {
        assert(m.word()=="[AM");
        auto x=m.shortText(false);
        assert(std::ranges::is_permutation(target.x,x));
        assert(generated.insert(x).second);
    }
    assert(generated.contains(target.x) && generated.size()==420);
}
