#pragma once

#include "subsets.hpp"

namespace turns {
using Entries=std::vector<uint64_t>;
inline constexpr uint64_t firstSize=26*26*26;
inline constexpr uint64_t secondSize=firstSize*26;

inline uint64_t number(std::string_view letters) {
    uint64_t value=0;
    for (char c:letters) value=26*value+uint64_t(c-'A');
    return value;
}

inline std::string letters(uint64_t index,unsigned length) {
    std::string text(length,'A');
    for (unsigned i=length;i-->0;index/=26) text[i]=char('A'+index%26);
    return text;
}

inline std::string phrase(uint64_t index) {
    return letters(index/secondSize,3)+"NOT"+letters(index%secondSize,4)+"MAN";
}

template<class F>
void neighbors(std::string& string,unsigned budget,F const& visit,unsigned start=0,unsigned distance=0) {
    visit(string,distance);
    if (distance==budget) return;
    for (unsigned i=start;i<string.size();++i) {
        auto old=string[i];
        for (char c='A';c<='Z';++c) if (old!=c) {
            string[i]=c;
            neighbors(string,budget,visit,i+1,distance+1);
        }
        string[i]=old;
    }
}

struct Anchor {
    Key key;
    unsigned changes;
};

inline std::vector<Anchor> profiles(std::string const& x) {
    std::vector<Anchor> result;
    auto sign=x.substr(3,3)+x.substr(10);
    std::string fixed="NOTMAN";
    neighbors(fixed,2,[&](std::string const& s,unsigned d) {
        Key key{};
        if (!assign(key,sign,s)) throw std::logic_error("Repeated anchor position");
        result.push_back({key,d});
    });
    return result;
}

inline Entries catalog(Plane const& table,std::string const& x) {
    auto bases=profiles(x);
    std::vector<Entries> rows(bases.size());
    auto open=x.substr(0,3)+x.substr(6,4);
    #pragma omp parallel for schedule(dynamic)
    for (size_t i=0;i<bases.size();++i) {
        auto [key,d]=bases[i];
        auto& data=rows[i];
        data.reserve(676*(d==0 ? 13301 : d==1 ? 176 : 1));
        for (char a='A';a<='Z';++a) for (char b='A';b<='Z';++b) {
            key[x[1]]=a;
            key[x[9]]=b;
            std::string output;
            for (char c:open) output+=key[c];
            const auto skip=table.minimum(key);
            neighbors(output,2-d,[&](std::string const& s,unsigned extra) {
                data.push_back((number(s)<<6)|((d+extra)<<4)|((d==0)<<3)|skip);
            });
        }
    }
    Entries result;
    result.reserve(33175376);
    for (auto& row:rows) {
        result.insert(result.end(),row.begin(),row.end());
        Entries{}.swap(row);
    }
    if (result.size()!=33175376) throw std::logic_error("Incomplete key census");
    std::sort(result.begin(),result.end());
    return result;
}

struct Thresholds {
    uint64_t text;
    std::array<std::array<uint8_t,3>,2> cost;
};

inline std::vector<Thresholds> merge(Entries const& entries) {
    std::vector<Thresholds> result;
    result.reserve(7500000);
    for (size_t i=0;i<entries.size();) {
        auto id=entries[i]>>6;
        Thresholds record{id,{{{7,7,7},{7,7,7}}}};
        do {
            auto bits=entries[i++]&63;
            auto distance=bits>>4;
            auto cost=static_cast<uint8_t>(bits&7);
            for (unsigned j=0;j<=((bits>>3)&1);++j)
                record.cost[j][distance]=std::min(record.cost[j][distance],cost);
        } while (i<entries.size() && entries[i]>>6==id);
        for (auto& row:record.cost) {
            row[1]=std::min(row[1],row[0]);
            row[2]=std::min(row[1],row[2]);
        }
        result.push_back(record);
    }
    return result;
}
}
