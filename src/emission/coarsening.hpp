#pragma once

#include "stencil.hpp"
#include <map>

namespace emission {
enum class Scope {early,late,both,full};

inline Scope scope(std::string_view label) {
    if (label=="early") return Scope::early;
    if (label=="late") return Scope::late;
    if (label=="both") return Scope::both;
    if (label=="full") return Scope::full;
    throw std::invalid_argument("Unknown set of observed signs");
}

struct Portions {
    double front{},ran{};
};

struct Coarsening {
    Scope subset;
    std::vector<unsigned> positions;
    std::vector<ReadingChoice> choices;
    std::vector<Portions> proportions;
    std::vector<unsigned> group;
    std::vector<double> inside;
    std::string reserved;

    Coarsening(std::vector<ReadingChoice> const& all,Scope mode):subset(mode) {
        if (mode!=Scope::late) positions={7,8,9};
        if (mode!=Scope::early) positions.insert(positions.end(),{26,28});
        if (mode==Scope::full) reserved="MOT";
        std::map<std::string,unsigned> catalog;
        for (auto const& c:all) {
            auto key=c.linked.substr(mode==Scope::late?3:0,positions.size());
            auto [it,added]=catalog.emplace(key,choices.size());
            unsigned id=it->second;
            if (added) {
                choices.push_back({c.text,key,0});
                proportions.emplace_back();
            }
            choices[id].prior+=c.prior;
            if (c.text[3]!='N') proportions[id].front+=c.prior;
            if (c.linked.starts_with("RAN")) proportions[id].ran+=c.prior;
            group.push_back(id);
        }
        for (unsigned i=0;i<choices.size();++i) {
            proportions[i].front/=choices[i].prior;
            proportions[i].ran/=choices[i].prior;
        }
        for (unsigned i=0;i<all.size();++i) inside.push_back(all[i].prior/choices[group[i]].prior);
    }
};

inline double remaining(Tagged const& s,Wheels const& wheels,std::string_view letters) {
    double correction=1;
    for (char c:letters) {
        auto const& node=wheels[s.nodes[c-'A']];
        correction*=double(node.size-node.seen)/node.size;
    }
    return correction;
}

struct Gap {
    std::array<std::array<double,26>,2> mass{};
    double corrected{};

    void observe(std::string const& text,unsigned letter,double p) {
        corrected+=p;
        if (text=="AIMGOTONORMAN") mass[0][letter]+=p;
        if (text=="ALMYOTONORMAN") mass[1][letter]+=p;
    }
};
}
