#pragma once

#include "coordinate.hpp"
#include <map>
#include <unordered_map>

namespace emission::selection {
struct Candidate {
    std::string text;
    double mass;
    unsigned rank,group,n,o,k;
    size_t branch;
    double within{};
};

struct Domain {
    unsigned base;
    std::vector<Candidate> rows;
    std::vector<std::string> classes{"union","leaders"};
    std::vector<double> prior;
    std::vector<unsigned> counts;
    std::unordered_map<unsigned,std::vector<unsigned>> members;
    std::vector<double> weights;

    Domain(linkage::Model const& model,std::vector<std::string> const& top,std::vector<std::string> const& starts)
        :base(model.base),weights(linkage::cells(base,5)) {
        if (base<8 || base>26 || top.empty()) throw std::invalid_argument("Invalid short-message sample");
        std::map<std::string,unsigned> lookup;
        for (auto const& prefix:starts) {
            if (prefix.size()!=5 || Observation(prefix,"").labels.size()!=5)
                throw std::invalid_argument("Invalid opening");
            for (unsigned char c:prefix)
                if (c<'A' || c>='A'+base) throw std::invalid_argument("Opening outside alphabet");
            if (lookup.emplace(prefix,classes.size()).second) classes.push_back(prefix);
        }
        prior.resize(classes.size());
        counts.resize(classes.size());
        std::unordered_map<std::string,unsigned> indices;
        auto insert=[&](std::string const& x,unsigned rank){
            if (x.size()!=13 || x[4]!=x[6] || x[4]!=x[8] || x[0]!=x[11] || x[2]!=x[10] || x[7]!=x[12] ||
                Observation(x,"").labels.size()!=8) throw std::invalid_argument("Not an injective reading");
            if (!indices.emplace(x,rows.size()).second) {
                if (rank) throw std::invalid_argument("Duplicate leader");
                return;
            }
            auto value=languageWeight(model,x);
            auto at=lookup.find(x.substr(0,5));
            unsigned group=at==lookup.end()?0:at->second;
            auto letter=[&](size_t i){return unsigned(x[i]-'A');};
            auto code=number(base,{letter(9),letter(0),letter(7),letter(1),letter(3)});
            weights.at(code)+=value;
            members[code].push_back(rows.size());
            rows.push_back({x,value,rank,group,letter(2),letter(4),letter(5),code});
            auto record=[&](unsigned i){
                prior[i]+=value;
                ++counts[i];
            };
            record(0);
            if (rank) record(1);
            if (group) record(group);
        };
        for (unsigned i=0;i<top.size();++i) insert(top[i],i+1);
        for (auto const& entry:lookup) {
            auto const& prefix=entry.first;
            std::string free;
            for (unsigned i=0;i<base;++i) if (prefix.find(char('A'+i))==prefix.npos) free+=char('A'+i);
            for (char k:free) for (char m:free) if (k!=m)
                for (char h:free) if (k!=h && m!=h)
                    insert(prefix+std::string{k,prefix[4],m,prefix[4],h,prefix[2],prefix[0],m},0);
        }
        for (unsigned j=2;j<classes.size();++j)
            if (counts[j]!=(base-5)*(base-6)*(base-7)) throw std::logic_error("Incomplete opening group");
        for (auto& r:rows) r.within=r.mass/weights[r.branch];
    }

    void accumulate(unsigned branch,Availability const& available,double weight,std::vector<double>& scores) const {
        for (auto i:members.at(branch)) {
            auto const& r=rows[i];
            scores[i]+=weight*r.within*available[r.n]*available[r.o]*available[r.k];
        }
    }

    std::vector<double> classify(std::vector<double> const& scores) const {
        if (scores.size()!=rows.size()) throw std::invalid_argument("Missing scores");
        std::vector<double> sums(classes.size());
        for (unsigned i=0;i<rows.size();++i) {
            auto const& r=rows[i];
            sums[0]+=scores[i];
            if (r.rank) sums[1]+=scores[i];
            if (r.group) sums[r.group]+=scores[i];
        }
        return sums;
    }
};
}
