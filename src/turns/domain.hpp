#pragma once

#include "score.hpp"

namespace turns {
inline constexpr std::string_view openLetters="ABCDEFGHJKLPQRTUVWXYZ";

struct Domain {
    unsigned r;
    Key forced{};
    std::string free;
    std::string deck;

    Domain(std::string const& x,std::string const& y,unsigned start):r(start) {
        if (r<15 || r>20 || !assign(forced,x,"IAMNOTONOYMIN") ||
            !assign(forced,y.substr(8,6),"INCHES") || !assign(forced,y.substr(start-1,7),"RADIANS"))
            throw std::invalid_argument("Incompatible placement");
        for (char c:y+x) if (deck.find(c)==deck.npos) {
            deck+=c;
            if (!forced[c]) free+=c;
        }
    }

    bool allows(char a,std::string_view added) const {
        if (added.empty()) return true;
        bool c=added.find('C')!=added.npos;
        bool nine=added.find('9')!=added.npos;
        if (a=='S') return r<20 && added=="k";
        if (openLetters.find(a)==openLetters.npos) return false;
        if ((c || nine) && a=='T') return false;
        return !c || (a!='A' && added.find_first_of("LPW")==added.npos);
    }

    std::string ordered(char a,std::string_view added) const {
        std::string result;
        for (char c:deck) if (forced[c]==a || (a!='S' || c!='k') && added.find(c)!=added.npos) result+=c;
        if (a=='S' && added.find('k')!=added.npos) result+='k';
        return result;
    }
};
}
