#include "../../src/emission/neighbor.hpp"
#include <cassert>
#include <set>

using namespace emission;
using namespace emission::neighbor;

bool equivalent(std::string_view a,std::string_view b) {
    if (a.size()!=b.size()) return false;
    for (size_t i=0;i<a.size();++i)
        for (size_t j=0;j<i;++j)
            if ((a[i]==a[j])!=(b[i]==b[j])) return false;
    return true;
}

std::optional<Site> exhaustive(Pair const& p,Design design) {
    auto side=design==Design::shortSide;
    auto const& line=side?p.x:p.y;
    std::map<std::tuple<unsigned,unsigned,bool>,Site> results;
    for (unsigned first=0;first+2<line.size();++first) {
        for (bool backwards:{false,true}) {
            auto trio=std::array<unsigned,3>{first,first+1,first+2};
            if (backwards) std::reverse(trio.begin(),trio.end());
            unsigned from=trio[design==Design::distant?2:1];
            char a=line[from],b=line[trio[side?2:0]];
            if (std::count(p.x.begin(),p.x.end(),a)!=1 || std::count(p.y.begin(),p.y.end(),a)!=1) continue;
            auto x=std::count(p.x.begin(),p.x.end(),b);
            auto y=std::count(p.y.begin(),p.y.end(),b);
            bool keep=side ? x==2 && y==0 : design==Design::adjacent ? x==0 && y==1 : y>=2;
            if (!keep) continue;
            auto gap=std::abs(int(from)-(side?9:7));
            results.emplace(std::make_tuple(gap,from,backwards),Site{design,trio});
        }
    }
    if (results.empty()) return {};
    return results.begin()->second;
}

void verify(Pair const& p,bool target) {
    unsigned count=target?2:0;
    for (Design d:{Design::shortSide,Design::adjacent,Design::distant}) {
        auto choice=select(p,d);
        assert(choice==exhaustive(p,d));
        if (choice) count+=6;
    }
    auto grouped=tasks(p,target);
    std::set<std::pair<Design,std::string>> seen;
    std::map<std::string,std::string> names;
    for (auto const& task:grouped) {
        auto key=fingerprint(task.obs);
        assert(!names.contains(key));
        for (auto const& alt:task.alternatives) {
            auto [site,ranks]=alt;
            assert(seen.emplace(site.design,ranks).second);
            auto x=p.x,y=p.y;
            auto& line=site.design==Design::shortSide?x:y;
            auto copy=line;
            for (unsigned j=0;j<ranks.size();++j)
                line[site.positions[j]]=copy[site.positions.at(ranks[j]-'1')];
            assert(equivalent(x+y,key));
            for (auto const& [id,example]:names)
                assert(equivalent(x+y,example)==(id==key));
            names.emplace(key,x+y);
        }
    }
    assert(count==seen.size());
}

int main() {
    auto target=examples("target",1).at(0);
    verify(target,true);
    auto data=neighborhoods(target,true);
    assert(data[0].rearrange(target.x,"132")=="AENz0K0M0N[AM");
    for (unsigned i:{1,3}) {
        auto y=data[i].rearrange(target.y,i==1?"213":"21");
        assert(equivalent(target.y,y));
        assert(!equivalent(target.x+target.y,target.x+y));
    }
    auto y=data[2].rearrange(target.y,"321");
    assert(!equivalent(target.y,y));
    for (auto const& code:{"z408","z340"})
        for (auto const& item:trial::examples(code))
            if (item.primary) verify(item.pair,false);
}
