#pragma once

#include "catalog.hpp"
#include <random>
#include <unordered_map>

namespace turns {
inline uint64_t signature(Key const& k,std::string_view distinct) {
    std::array<uint8_t,128> code{};
    uint8_t next=1;
    for (char a:unitLetters) code[a]=next++;
    uint64_t id=0;
    for (char c:distinct) {
        auto& v=code[k[c]];
        if (!v) v=next++;
        id=(id<<5)|v;
    }
    return id;
}

struct Trials {
    std::string mode;
    unsigned id;
    std::string text;
};

inline std::vector<Trials> arrangements(std::string const& x,std::string const& y,unsigned samples) {
    auto shuffle=[engine=std::mt19937(0x5e7a2431u)](std::string& t) mutable {
        for (size_t n=t.size();n>1;--n) {
            uint64_t end=(uint64_t{1}<<32)/n*n;
            uint64_t value;
            do value=engine(); while (value>=end);
            std::swap(t[value%n],t[n-1]);
        }
    };
    std::vector<unsigned> shared,single;
    std::string a,b;
    for (unsigned i=0;i<y.size();++i) {
        if (x.find(y[i])!=x.npos) {
            shared.push_back(i);
            a+=y[i];
        }
        if (std::count(y.begin(),y.end(),y[i])==1) {
            single.push_back(i);
            b+=y[i];
        }
    }
    if (a.size()!=5 || b.size()!=26) throw std::invalid_argument("Unrecognized inventory");
    std::vector<Trials> result;
    auto submit=[&](std::string mode,unsigned id,std::vector<unsigned> const& pos,std::string const& from) {
        auto trial=y;
        for (size_t i=0;i<pos.size();++i) trial[pos[i]]=from[i];
        result.push_back({mode,id,trial});
    };
    std::sort(a.begin(),a.end());
    unsigned id=0;
    do submit("labels",id++,shared,a); while (std::next_permutation(a.begin(),a.end()));
    for (unsigned i=0;i<samples;++i) {
        auto trial=b;
        shuffle(trial);
        submit("single",i,single,trial);
    }
    for (unsigned i=0;i<samples;++i) {
        auto trial=y;
        shuffle(trial);
        result.push_back({"all",i,trial});
    }
    return result;
}

using Classes=std::vector<uint32_t>;
struct ClassHash {
    size_t operator()(Classes const& v) const {
        size_t a=0;
        for (auto id:v) a=(a^id)*0x9e3779b97f4a7c15ull;
        return a;
    }
};

struct Grouping {
    std::vector<Key> keys;
    std::vector<Classes> sets;

    Entries variants(std::string const& x) {
        auto distinct=Pattern(x).distinct;
        auto open=x.substr(0,3)+x.substr(6,4);
        std::unordered_map<uint64_t,uint32_t> ids;
        Entries entries;
        entries.reserve(33175376);
        for (auto const& anchor:profiles(x)) {
            auto k=anchor.key;
            for (char a='A';a<='Z';++a) for (char b='A';b<='Z';++b) {
                k[x[1]]=a;
                k[x[9]]=b;
                auto [at,fresh]=ids.try_emplace(signature(k,distinct),keys.size());
                if (fresh) keys.push_back(k);
                uint64_t id=at->second;
                std::string text;
                for (char c:open) text+=k[c];
                neighbors(text,2-anchor.changes,[&](std::string const& s,unsigned) {
                    entries.push_back((number(s)<<24)|id);
                });
            }
        }
        if (entries.size()!=33175376 || keys.size()>=(1u<<24))
            throw std::logic_error("Invalid key groups");
        std::sort(entries.begin(),entries.end());
        entries.erase(std::unique(entries.begin(),entries.end()),entries.end());
        return entries;
    }

    template<class F>
    void index(std::string const& x,F const& visit) {
        auto entries=variants(x);
        std::unordered_map<Classes,uint32_t,ClassHash> lookup;
        Classes here;
        for (size_t i=0;i<entries.size();) {
            uint64_t text=entries[i]>>24;
            here.clear();
            do here.push_back(entries[i++]&0xffffffu); while (i<entries.size() && entries[i]>>24==text);
            auto [at,fresh]=lookup.try_emplace(here,sets.size());
            if (fresh) sets.push_back(here);
            visit(text,at->second);
        }
    }

    template<class F>
    void filter(Plane const& table,F const& visit) const {
        std::vector<uint8_t> valid(keys.size());
        for (size_t i=0;i<keys.size();++i) valid[i]=table.minimum(keys[i],4)<=4;
        for (size_t i=0;i<sets.size();++i)
            if (std::ranges::any_of(sets[i],[&](auto k){return valid[k]!=0;})) visit(i);
    }
};
}
