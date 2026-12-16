#pragma once

#include "words.hpp"
#include "../turns/score.hpp"
#include <unordered_map>

namespace diagonal {
using Index=std::unordered_map<std::string,std::vector<std::string>>;

inline Index indexWords(std::string_view x,Strings const& words) {
    Index index;
    for (auto const& w:history::strict(x,words)) index[history::signature(x,w)].push_back(w);
    return index;
}

struct Intersection {
    unsigned pairs{},single{},sources{};
    std::map<std::string,unsigned> matched;
    void add(std::string const& key,unsigned n) {
        pairs+=n;
        single=std::max(single,matched[key]+=n);
        sources=matched.size();
    }
};

struct Summary {
    unsigned peak{},largest{},groups{},selected{},total{},ways{};
    void merge(Intersection const& value,bool fixed) {
        if (fixed) selected=value.pairs;
        total+=value.pairs;
        ways+=value.pairs>0;
        largest=std::max(largest,value.single);
        groups=std::max(groups,value.sources);
        peak=std::max(peak,value.pairs);
    }
};

struct Control {
    std::string sample,labels;
    Summary value;
};

inline void matched(std::string const& group,std::string_view x,std::string_view y,std::string const& shortWord,
                    std::string const& longWord,std::string const& key,std::ostream& os) {
    turns::Key k{};
    if (!turns::assign(k,x,shortWord) || !turns::assign(k,y,longWord)) throw std::logic_error("Missing exact match");
    auto p=turns::Measures(turns::projection(k,x,y));
    os<<group<<'\t'<<key<<'\t'<<p.low.skips<<'\t'<<p.low.breaks<<'\t'<<p.affected<<'\t'
      <<p.breaksAtSkips<<'\t'<<p.skipsAtBreaks<<'\n';
}

inline void control(std::string_view x,std::string_view y,std::string const& base,std::string const& directory) {
    std::ofstream hits(directory+"hits.tsv"),values(directory+"labels.tsv");
    hits<<"sample\tsignature\tskips\tbreaks\tletters\tbreaks_at_skips\tskips_at_breaks\n";
    values<<"sample\tfamily\ttags\tselected\thighest\tper_signature\tsignatures\ttotal\tconditions\n";
    auto left=history::short_sets(base);
    auto right=blocks(base);
    auto cap=history::placements(y);
    auto perm=history::permutations();
    auto caps=perm;
    std::erase_if(caps,[](auto const& s){return !s.ends_with("[z");});
    std::vector<Control> templates;
    for (auto const& s:cap) templates.push_back({"capitals",s,{}});
    for (auto const& s:perm) templates.push_back({"all",s,{}});
    for (auto const& s:caps) templates.push_back({"three",s,{}});
    std::map<Order,Groups> rhs;
    std::set<std::pair<Order,Order>> unique;
    for (auto const& c:trials()) unique.emplace(c.shortRoute,c.longRoute);
    for (auto const& [_,q]:unique) if (!rhs.contains(q)) {
        auto t=in_order(y,q);
        for (auto const& [title,words]:right) {
            auto pool=words;
            std::erase_if(pool,[](auto const& w){return w.size()!=32;});
            rhs[q][title]=history::strict(t,pool);
        }
    }
    for (std::string group:{"combined","wiki","generated"}) {
        auto results=templates;
        auto& words=left.at(group);
        std::erase_if(words,[](auto const& w){return w.size()!=13;});
        std::map<Order,Index> lhs;
        for (auto const& [p,q]:unique) {
            auto u=in_order(x,p),v=in_order(y,q);
            if (!lhs.contains(p)) lhs[p]=indexWords(u,left.at(group));
            auto const& a=lhs.at(p);
            if (a.empty()) continue;
            for (auto const& [title,b]:rhs.at(q)) {
                if (b.empty()) continue;
                bool fixed=p==routes::stride(13,1) && q==routes::diagonal(2,17,15,0,14) && title=="first";
                for (auto& t:results) {
                    Intersection c;
                    for (auto const& w:b) {
                        auto label=history::signature(v,w,t.labels);
                        auto it=a.find(label);
                        if (it==a.end()) continue;
                        c.add(label,it->second.size());
                        if (t.labels==shared && t.sample=="capitals")
                            for (auto const& word:it->second) matched(group,u,v,word,w,label,hits);
                    }
                    t.value.merge(c,fixed);
                }
            }
        }
        for (auto const& t:results) {
            auto const& s=t.value;
            values<<group<<'\t'<<t.sample<<'\t'<<t.labels<<'\t'<<s.selected<<'\t'<<s.peak<<'\t'<<s.largest
                  <<'\t'<<s.groups<<'\t'<<s.total<<'\t'<<s.ways<<'\n';
        }
    }
    hits.close();
    values.close();
    if (!hits || !values) throw std::runtime_error("Writing comparison failed");
}
}
