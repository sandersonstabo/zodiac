#pragma once

#include "window.hpp"

namespace runs::window {
struct Replacements {
    bool n,c,h;
};

inline Replacements replacements(Inventory const& stock,bool pad,bool six,Slots const& v) {
    auto [a,e,n,z,c,k,m,h]=v;
    unsigned paired=a|n|c|(six?k:0);
    if (paired&bit('D')) return {};
    unsigned root=a|n|c|k|e|z;
    unsigned used=root|m|h;
    bool spare=pad || (stock.lone&~used&~bit('C'));
    bool fixed=spare || !(root&bit('L')) || ((m|h)&bit('O')) || (a==bit('S') && h==bit('E') && !(root&bit('O')));
    bool early=m==bit('H') && h==bit('N');
    bool late=e==bit('H') && n==bit('E') && z==bit('S');
    bool tail=e==bit('I') && n==bit('N') && z==bit('C') &&
        (!six || k==bit('E')) && !((k|c)&bit('S')) && (spare || ((bit('L')|bit('O'))&~root));
    return {spare && !(used&bit('H')) && m==bit('C') && h==bit('I'),
        (!(used&bit('H')) && fixed) || early || late,
        !(used&bit('C')) || tail};
}
}
