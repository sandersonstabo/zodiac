#pragma once

#include "trial.hpp"
#include <map>
#include <optional>
#include <tuple>

namespace emission::neighbor {

enum class Design {shortSide, adjacent, distant, across};

struct Site {
    Design design;
    std::array<unsigned,3> positions;
    bool operator==(Site const&) const = default;

    unsigned width() const { return design==Design::across ? 2 : 3; }

    std::string label() const {
        switch (design) {
            case Design::shortSide: return "short";
            case Design::adjacent: return "adjacent";
            case Design::distant: return "distant";
            case Design::across: return "across";
        }
        throw std::logic_error("Invalid design");
    }

    std::string rearrange(std::string const& text,std::string_view ranks) const {
        if (ranks.size()!=width()) throw std::invalid_argument("Invalid order length");
        auto result=text;
        unsigned seen=0;
        for (unsigned i=0;i<width();++i) {
            auto j=unsigned(ranks[i]-'1');
            if (j>=width() || (seen>>j&1u)) throw std::invalid_argument("Expected a permutation");
            seen|=1u<<j;
            result.at(positions[i])=text.at(positions[j]);
        }
        return result;
    }

    Observation observe(Pair const& p,std::string_view ranks) const {
        if (design==Design::shortSide) return Observation(rearrange(p.x,ranks),p.y);
        return Observation(p.x,rearrange(p.y,ranks));
    }
};

inline std::optional<Site> select(Pair const& pair,Design design) {
    if (design==Design::across) throw std::invalid_argument("No local control for the across-row exchange");
    bool shortSide=design==Design::shortSide;
    auto const& text=shortSide?pair.x:pair.y;
    int aim=shortSide?9:7;
    int source=design==Design::distant?2:1;
    int dest=shortSide?2:0;
    std::optional<Site> best;
    std::tuple<int,int,bool> score;
    for (int i=0;i<int(text.size());++i) {
        char shared=text.at(i);
        if (std::ranges::count(pair.x,shared)!=1 || std::ranges::count(pair.y,shared)!=1) continue;
        for (int direction:{1,-1}) {
            auto index=[&](int j){return i+(j-source)*direction;};
            if (std::min(index(0),index(2))<0 || std::max(index(0),index(2))>=int(text.size())) continue;
            char other=text[index(dest)];
            if (shortSide) {
                if (std::ranges::count(pair.x,other)!=2 || pair.y.find(other)!=pair.y.npos) continue;
            } else if (design==Design::adjacent) {
                if (std::ranges::count(pair.y,other)!=1 || pair.x.find(other)!=pair.x.npos) continue;
            } else if (std::ranges::count(pair.y,other)<2) continue;
            auto priority=std::make_tuple(std::abs(i-aim),i,direction<0);
            if (!best || priority<score) {
                best=Site{design,{unsigned(index(0)),unsigned(index(1)),unsigned(index(2))}};
                score=priority;
            }
        }
    }
    return best;
}

inline std::vector<Site> neighborhoods(Pair const& pair,bool target) {
    std::vector<Site> sites;
    for (auto design:{Design::shortSide,Design::adjacent,Design::distant}) {
        auto s=select(pair,design);
        if (s) sites.push_back(*s);
    }
    if (target) {
        if (sites.size()!=3 || sites[0].positions!=std::array<unsigned,3>{8,9,10} ||
                sites[1].positions!=std::array<unsigned,3>{6,7,8} ||
                sites[2].positions!=std::array<unsigned,3>{5,6,7})
            throw std::logic_error("Target no longer fits the templates");
        sites.push_back({Design::across,{7,20,0}});
    }
    return sites;
}

inline std::string fingerprint(Observation const& obs) {
    std::string result;
    for (auto c:obs.path) result+=char('A'+c.id);
    return result;
}

struct Variant {
    Site site;
    std::string ranks;
};

struct Task {
    Observation obs;
    std::vector<Variant> alternatives;
};

inline std::vector<Task> tasks(Pair const& p,bool target) {
    std::vector<Task> result;
    std::map<std::string,size_t> seen;
    for (auto s:neighborhoods(p,target)) {
        std::string ranks=s.width()==2?"12":"123";
        do {
            auto obs=s.observe(p,ranks);
            auto [entry,fresh]=seen.emplace(fingerprint(obs),result.size());
            if (fresh) result.push_back({std::move(obs),{}});
            result.at(entry->second).alternatives.push_back({s,ranks});
        } while (std::next_permutation(ranks.begin(),ranks.end()));
    }
    return result;
}

}
