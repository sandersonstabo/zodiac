#pragma once

#include "gaps.hpp"
#include <unordered_map>
#include <optional>
#include <numeric>

namespace surroundings {
using Size=unsigned __int128;
using Cells=std::array<Bits,19>;
using Subsets=std::array<Bits,26>;
using Parts=std::array<unsigned,3>;

inline std::string decimal(Size n) {
    if (n==0) return "0";
    std::string digits;
    while (n>0) {
        digits+=char('0'+n%10);
        n/=10;
    }
    std::reverse(digits.begin(),digits.end());
    return digits;
}

inline Size size(Cells const& grid) {
    Size result=1;
    for (Bits mask:grid) result*=std::popcount(mask);
    return result;
}

struct Layout {
    std::string x,y;
    unsigned r,i;
    Key fixed;
    std::string outside,free;
    std::array<Bits,128> flag{};
    unsigned pairs{};
    Parts widths{};

    Layout(std::string shortSigns,std::string longSigns,unsigned first,unsigned second,Key const& key)
        : x(std::move(shortSigns)),y(std::move(longSigns)),r(first),i(second),fixed(key) {
        if (!r || !i || r+6>32 || i+5>32 || (r+7>i && i+6>r) ||
            !assign(fixed,y.substr(r-1,7),"RADIANS") || !assign(fixed,y.substr(i-1,6),"INCHES"))
            throw std::invalid_argument("Unmatched units");
        for (char c:x) if (!fixed[c]) throw std::invalid_argument("Short key missing");
        for (unsigned n=1;n<=32;++n) {
            if ((n>=r && n<r+7) || (n>=i && n<i+6)) continue;
            outside+=y[n-1];
            ++widths[unsigned(n>=r)+unsigned(n>=i)];
        }
        const Pattern signs(y);
        for (char c:signs.distinct)
            if (!fixed[c] && std::count(y.begin(),y.end(),c)>1) free+=c;
        pairs=free.size();
        for (char c:signs.distinct)
            if (!fixed[c] && std::count(y.begin(),y.end(),c)==1) free+=c;
        for (size_t n=0;n<free.size();++n) flag[free[n]]=Bits{1}<<n;
        if (pairs>3 || free.size()>19 || outside.size()!=19) throw std::invalid_argument("Unknown dimensions");
    }

    Bits all() const {return (Bits{1}<<free.size())-1;}
    Bits repeats() const {return (Bits{1}<<pairs)-1;}
    Bits singles() const {return all()^repeats();}

    Cells lift(Subsets const& permitted) const {
        Cells values{},out{};
        for (unsigned a=0;a<26;++a)
            each(permitted[a],[&](int i){values[i]|=Bits{1}<<a;});
        for (unsigned i=0;i<19;++i) {
            char c=outside[i];
            out[i]=fixed[c]?letter(fixed[c]):values[std::countr_zero(flag[c])];
        }
        return out;
    }

    Size unconstrained() const {
        Size value=1;
        for (size_t n=0;n<free.size();++n) value*=26;
        return value;
    }
};

struct State {
    Bits chosen{},choices{};
    bool operator==(State const&) const = default;
};

struct Range {
    Bits permitted;
    unsigned minimum,maximum;
};

class Axis {
    std::string first;
    std::string second;
    std::array<Bits,32> which{};
    std::unordered_map<Bits,Value> scores;
    std::array<std::array<Range,5>,8> root{};
    unsigned threshold=0;

    unsigned measure(Bits mask) const {
        char letters[32];
        unsigned seen=0;
        for (size_t i=0;i<second.size();++i)
            if ((which[i]&mask) || !which[i]) letters[seen++]=second[i];
        return fee(first,std::string_view(letters,seen),threshold);
    }

public:
    void prepare(Layout const& p,char a,unsigned budget) {
        first=observed(p.x,p.fixed,a);
        for (char c:p.y) if (!p.fixed[c] || p.fixed[c]==a) {
            which[second.size()]=p.flag[c];
            second+=c;
        }
        threshold=budget;
        for (Bits m=0;m<=p.repeats();++m) {
            unsigned low=score(m);
            for (unsigned cap=0;cap<=budget;++cap) {
                if (low>cap) {
                    root[m][cap]={0,low,low};
                    continue;
                }
                root[m][cap]=narrow({m,p.singles()},cap);
            }
        }
    }

    unsigned score(Bits mask) {
        auto [it,fresh]=scores.try_emplace(mask);
        if (fresh) it->second=measure(mask);
        return it->second;
    }

    Range initial(Bits m,unsigned cap) const {return root[m][cap];}

    Range narrow(State s,unsigned cap) {
        unsigned low=score(s.chosen);
        Bits valid=s.choices;
        if (score(s.chosen|valid)>cap)
            each(s.choices,[&](int i) {
                Bits added=Bits{1}<<i;
                if (score(s.chosen|added)>cap) valid^=added;
            });
        return {valid,low,score(s.chosen|valid)};
    }

    Bits split(State s,unsigned low) {
        Bits conflict=s.choices;
        each(s.choices,[&](int i) {
            Bits smaller=conflict^(Bits{1}<<i);
            if (score(s.chosen|smaller)>low) conflict=smaller;
        });
        if (!conflict) throw std::logic_error("Missing split");
        return conflict&-conflict;
    }
};

using Assignment=std::array<State,26>;

class Partition {
    Layout const& plan;
    std::array<Axis,26> axes;
    unsigned budget;

    template<class F>
    void divide(Assignment domains,bool root,F const& visit) {
        unsigned low=0;
        std::array<unsigned,26> costs{};
        for (unsigned j=0;j<26;++j) {
            costs[j]=root?axes[j].initial(domains[j].chosen,budget).minimum:axes[j].score(domains[j].chosen);
            low+=costs[j];
            if (low>budget) return;
        }
        unsigned high=0,pivot=26,maxDiff=0;
        Bits occupied=0;
        Subsets permitted{};
        for (unsigned j=0;j<26;++j) {
            unsigned limit=budget-low+costs[j];
            auto& s=domains[j];
            auto options=root?axes[j].initial(s.chosen,limit):axes[j].narrow(s,limit);
            s.choices=options.permitted;
            permitted[j]=s.chosen|s.choices;
            occupied|=permitted[j];
            high+=options.maximum;
            unsigned diff=options.maximum-costs[j];
            if (diff>maxDiff) {
                maxDiff=diff;
                pivot=j;
            }
        }
        if (occupied!=plan.all()) return;
        if (high<=budget) {
            visit(plan.lift(permitted));
            return;
        }
        if (pivot==26) throw std::logic_error("Unsplit constraints");
        auto mask=axes[pivot].split(domains[pivot],costs[pivot]);
        domains[pivot].choices^=mask;
        divide(domains,false,visit);
        for (auto& d:domains) d.choices&=~mask;
        domains[pivot].chosen|=mask;
        divide(domains,false,visit);
    }

    template<class F>
    void assign(Assignment& domains,unsigned at,F const& visit) {
        if (at==plan.pairs) {
            divide(domains,true,visit);
            return;
        }
        Bits bit=Bits{1}<<at;
        for (auto& d:domains) {
            d.chosen|=bit;
            assign(domains,at+1,visit);
            d.chosen^=bit;
        }
    }

public:
    Partition(Layout const& p,unsigned limit) : plan(p),budget(limit) {
        if (budget>4) throw std::invalid_argument("Skip bound too large");
        for (unsigned j=0;j<26;++j) axes[j].prepare(plan,char('A'+j),budget);
    }

    template<class F>
    void enumerate(F const& visit) {
        Assignment domains{};
        for (auto& d:domains) d.choices=plan.singles();
        assign(domains,0,visit);
    }
};

template<class F>
void ordinary(Layout const& p,F const& visit) {
    Subsets choices{};
    choices.fill(p.singles());
    auto scan=[&](auto& self,unsigned at) -> void {
        if (at==p.pairs) {
            visit(p.lift(choices));
            return;
        }
        Bits bit=Bits{1}<<at;
        for (auto& a:choices) {
            a|=bit;
            self(self,at+1);
            a^=bit;
        }
    };
    scan(scan,0);
}
}
