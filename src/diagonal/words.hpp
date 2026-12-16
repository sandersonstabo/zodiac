#pragma once

#include "shape.hpp"
#include "../clues.hpp"
#include <bit>
#include <sstream>

namespace diagonal {
using history::Strings;
using Labels=std::array<uint32_t,5>;

struct Profile {
    Labels symbols;
    unsigned cost;
    auto operator<=>(Profile const&) const = default;
};

class Format {
    std::vector<std::array<int,3>> groups;
public:
    explicit Format(std::string_view signs) {
        std::string labels(shared);
        for (char c:signs)
            if (labels.find(c)==std::string::npos && std::ranges::count(signs,c)>1) labels+=c;
        for (char c:labels) {
            std::array<int,3> cells{-1,-1,-1};
            size_t n=0;
            for (unsigned j=0;j<signs.size();++j) if (signs[j]==c) cells.at(n++)=j;
            if (groups.size()<5 && (n==0 || (signs.size()==32 && n>1) || n>2))
                throw std::invalid_argument("Unsupported shared group");
            groups.push_back(cells);
        }
    }

    Profile evaluate(std::string_view word) const {
        Profile result{};
        unsigned index=0;
        for (auto const& group:groups) {
            uint32_t possible=0;
            for (auto i:group) if (i>=0 && word[i]!='?') possible|=1u<<(word[i]-'A');
            if (possible) result.cost+=std::popcount(possible)-1;
            if (index<5) result.symbols[index]=possible?possible:~0u;
            ++index;
        }
        return result;
    }
};

inline unsigned repairs(Profile const& a,Profile const& b) {
    unsigned score=a.cost+b.cost;
    for (unsigned j=0;j<5;++j) score+=!(a.symbols[j]&b.symbols[j]);
    return score;
}

using Count=uint64_t;
using Spectrum=std::array<Count,14>;

struct Pool {
    std::string name;
    Spectrum histogram{};
    std::vector<std::pair<Profile,unsigned>> entries;
    unsigned minimum=13;
    Count count=0;
    Pool(std::string title,std::string_view signs,Strings const& source):name(std::move(title)) {
        Format parse(signs);
        std::map<Profile,unsigned> grouped;
        for (auto const& word:source) if (word.size()==signs.size()) {
            auto profile=parse.evaluate(word);
            ++histogram.at(profile.cost);
            ++grouped[profile];
            minimum=std::min(minimum,profile.cost);
            ++count;
        }
        if (!count) throw std::invalid_argument("No texts");
        entries.assign(grouped.begin(),grouped.end());
        std::sort(entries.begin(),entries.end(),[](auto const& a,auto const& b){
            return a.first.cost<b.first.cost;
        });
    }
};

struct Joint {
    Spectrum histogram{};
    unsigned minimum=13;
    Count ties=0;
};

inline Joint combine(Pool const& a,Pool const& b) {
    Joint value;
    for (auto const& [p,n]:a.entries) {
        if (p.cost+b.minimum>std::max(2u,value.minimum)) break;
        for (auto const& [q,m]:b.entries) {
            if (p.cost+q.cost>std::max(2u,value.minimum)) break;
            auto distance=repairs(p,q);
            auto amount=Count(n)*m;
            if (distance<=2) value.histogram[distance]+=amount;
            if (distance<value.minimum) {
                value.ties=amount;
                value.minimum=distance;
            } else if (distance==value.minimum) value.ties+=amount;
        }
    }
    return value;
}

using Groups=std::map<std::string,Strings>;

inline Groups candidates(std::string const& base) {
    Groups groups{
        {"history",history::short_sets(base).at("combined")},
        {"anchors",{"???NOT????MAN"}},
        {"only",{"IAMNOTONLYMAN"}},
        {"norman",{"AIMNOTONORMAN"}},
        {"neuman",{"ALFREDENEUMAN"}}
    };
    return groups;
}

inline Groups blocks(std::string const& base) {
    auto words=clues::language();
    return {{"direct",history::select(base+"/direct.tsv",1,32,0)},
            {"first",words.at("order")},{"second",words.at("reverse")}};
}

inline std::vector<Pool> profiles(std::string_view signs,Groups const& group) {
    std::vector<Pool> values;
    for (auto const& [name,collection]:group) values.emplace_back(name,signs,collection);
    return values;
}

struct Trial {
    std::string family;
    unsigned a,b;
    Order shortRoute,longRoute;
};

inline std::vector<Trial> trials() {
    std::vector<Trial> result;
    auto identity=routes::stride(32,1);
    for (unsigned a=1;a<13;++a) for (unsigned b=0;b<17;++b)
        result.push_back({"native",a,b,routes::stride(13,a),b?routes::diagonal(2,17,15,0,b):identity});
    for (unsigned d=1;d<17;++d) {
        auto x=projected(13,d),y=projected(32,d);
        result.push_back({"projection",d,d,x,y});
        result.push_back({"only_long",2,d,routes::stride(13,1),y});
        result.push_back({"only_short",d,0,x,identity});
    }
    return result;
}

inline void evaluate(std::string_view x,std::string_view y,std::string const& base,std::ostream& table) {
    auto left=candidates(base),right=blocks(base);
    auto choices=trials();
    std::map<Order,std::vector<Pool>> shorts,longs;
    for (auto const& c:choices) {
        if (!shorts.contains(c.shortRoute)) shorts.emplace(c.shortRoute,profiles(in_order(x,c.shortRoute),left));
        if (!longs.contains(c.longRoute)) longs.emplace(c.longRoute,profiles(in_order(y,c.longRoute),right));
    }
    table<<"family\tshort_step\tlong_step\tshort_set\tlong_set\tshort_count\tlong_count"
           "\tshort_exact\tshort_one\tshort_two\tlong_exact\tlong_one\tlong_two\tminimum_short\tminimum_long"
           "\tjoint_exact\tjoint_one\tjoint_two\tminimum_pair\tminimum_count\n";
    std::vector<std::string> lines(choices.size());
    #pragma omp parallel for schedule(dynamic,1)
    for (size_t i=0;i<choices.size();++i) {
        auto const& c=choices[i];
        std::ostringstream out;
        for (auto const& a:shorts.at(c.shortRoute)) for (auto const& b:longs.at(c.longRoute)) {
            auto result=combine(a,b);
            out<<c.family<<'\t'<<c.a<<'\t'<<c.b<<'\t'<<a.name<<'\t'<<b.name<<'\t'<<a.count<<'\t'<<b.count;
            for (auto group:{&a,&b}) for (unsigned j=0;j<=2;++j) out<<'\t'<<group->histogram[j];
            out<<'\t'<<a.minimum<<'\t'<<b.minimum;
            for (unsigned j=0;j<=2;++j) out<<'\t'<<result.histogram[j];
            out<<'\t'<<result.minimum<<'\t'<<result.ties<<'\n';
        }
        lines[i]=out.str();
    }
    for (auto const& line:lines) table<<line;
}
}
