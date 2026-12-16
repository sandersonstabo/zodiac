#pragma once

#include "../turns/score.hpp"
#include <bit>

namespace surroundings {
using namespace turns;

using Bits=uint32_t;
using Value=uint8_t;
inline constexpr Bits alphabet=(Bits{1}<<26)-1;

inline constexpr Bits letter(char a) {return Bits{1}<<(a-'A');}

template<class F>
inline void each(Bits set,F const& visit) {
    for (;set;set&=set-1) visit(std::countr_zero(set));
}

class Walk {
    std::array<Value,45> steps{};
    std::array<int8_t,32> index{};
    unsigned count=0,split=0,period=0;

    void append(std::string_view s,std::array<Value,128>& code) {
        for (unsigned char c:s) {
            if (!code[c]) {
                if (period==32) throw std::invalid_argument("Too many signs");
                code[c]=static_cast<Value>(++period);
            }
            steps[count++]=code[c]-1;
        }
    }

    bool visit(unsigned pos,unsigned slot,unsigned left,Bits occupied) {
        if (pos==count) return true;
        auto sign=steps[pos];
        int old=index[sign];
        if (old>=0) {
            unsigned need=pos==split?0:(old+period-slot-1)%period;
            return need<=left && visit(pos+1,old,left-need,occupied);
        }
        unsigned bound=pos==split?period:std::min(left+1,period);
        for (unsigned d=0;d<bound;++d) {
            unsigned next=pos==split?d:(slot+d+1)%period;
            Bits bit=Bits{1}<<next;
            if (occupied&bit) continue;
            index[sign]=static_cast<int8_t>(next);
            if (visit(pos+1,next,pos==split?left:left-d,occupied|bit)) return true;
            index[sign]=-1;
        }
        return false;
    }

public:
    Walk(std::string_view x,std::string_view y) {
        if (x.size()+y.size()>steps.size()) throw std::invalid_argument("Too many cells");
        std::array<Value,128> code{};
        append(x,code);
        split=count;
        append(y,code);
    }

    unsigned minimum(unsigned limit) {
        if (count==period || period<2) return 0;
        index.fill(-1);
        index[steps[0]]=0;
        unsigned lower=0;
        for (unsigned i=1;i<count;++i)
            if (i!=split && steps[i-1]==steps[i]) lower+=period-1;
        for (unsigned d=lower;d<=limit;++d) if (visit(1,0,d,1)) return d;
        return limit+1;
    }
};

inline unsigned fee(std::string_view x,std::string_view y,unsigned limit=4) {
    return Walk(x,y).minimum(limit);
}

inline std::string observed(std::string_view text,Key const& k,char a) {
    std::string result;
    for (char c:text) if (k[c]==a) result+=c;
    return result;
}

inline unsigned minimum(std::string_view x,std::string_view y,Key const& k,unsigned limit=4) {
    unsigned total=0;
    for (char c='A';c<='Z';++c) {
        total+=fee(observed(x,k,c),observed(y,k,c),limit-total);
        if (total>limit) break;
    }
    return total;
}
}
