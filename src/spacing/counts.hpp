#pragma once

#include "lexicon.hpp"
#include <gmpxx.h>

namespace spacing {
using Number = mpz_class;

struct Counts {
    Number literal, error;

    Number score(Weight k) const { return k*literal + error; }

    void add(Counts const& x) {
        literal += x.literal;
        error += x.error;
    }
};

inline Counts join(Counts const& x, Counts const& y) {
    return {x.literal*y.literal,x.literal*y.error+x.error*y.literal};
}

struct Bound {
    Number literal, error, joint;

    static Bound tight(Counts const& c, Weight k) {
        return {c.literal,c.error,c.score(k)};
    }

    void add(Bound const& x) {
        literal += x.literal;
        error += x.error;
        joint += x.joint;
    }
};

inline Bound best(Bound const& a, Bound const& b) {
    return {std::max(a.literal,b.literal),std::max(a.error,b.error),std::max(a.joint,b.joint)};
}

inline Bound chain(Bound const& a, Bound const& b) {
    Number x = a.error*b.literal;
    Number y = a.literal*b.error;
    Number p = a.joint*b.literal + y;
    Number q = x + a.literal*b.joint;
    return {a.literal*b.literal,x+y,std::min(p,q)};
}

struct Split {
    Counts chosen;
    Bound other;

    void add(Split const& x) {
        chosen.add(x.chosen);
        other.add(x.other);
    }
};

inline Split attach(Split const& left, Split const& right, Weight k) {
    auto a = chain(Bound::tight(left.chosen,k),right.other);
    auto b = chain(left.other,best(Bound::tight(right.chosen,k),right.other));
    return {join(left.chosen,right.chosen),best(a,b)};
}

inline Weight capped(Weight total, Weight choices, Weight largest) {
    return choices && largest > total/choices ? total : choices*largest;
}

inline Bound rivals(Index const& index, Hits const& mask, std::string_view planned,
                    size_t hidden, Weight k, Number const& scale) {
    if (!hidden) return {};
    auto top = mask.first;
    if (top != absent && index[top].text == planned) top = mask.second;
    Weight literal = index.count(top);
    Weight atVisible = capped(mask.different,25*(planned.size()-hidden),index.count(mask.near));
    Weight atHidden = capped(mask.equal,25*hidden,index.count(mask.first));
    Weight error = std::min(atVisible+atHidden,index.heaviest(25*planned.size()));
    Number direct = Number(k)*literal+error;
    Number adjusted = Number(k-1)*literal+atVisible+mask.equal;
    Number joint = std::min(direct,adjusted);
    return {scale*literal,scale*error,scale*joint};
}

struct Path {
    Number count;
    std::string words;
    std::string display;

    void improve(Number const& prefix, std::string const& text, std::string_view mask, Path const& tail) {
        Number combined = prefix*tail.count;
        if (!combined || combined < count) return;
        std::string part(text);
        for (size_t i = 0; i < part.size(); ++i)
            if (mask[i] != '.') part[i] = mask[i];
        auto candidate = part + tail.display;
        auto source = text + (tail.words.empty() ? "" : " "+tail.words);
        if (combined == count && std::tie(display,words) <= std::tie(candidate,source)) return;
        *this = {std::move(combined),std::move(source),std::move(candidate)};
    }
};

struct Paths {
    Path literal, error;
    Counts total;

    void offer(Index const& index, Hits const& hits, Number const& scale,
               std::string_view key, Paths const& suffix) {
        total.add(join({scale*hits.equal,scale*hits.different},suffix.total));
        if (hits.first != absent) {
            auto const& x = index[hits.first];
            Number p = scale*x.count;
            literal.improve(p,x.text,key,suffix.literal);
            error.improve(p,x.text,key,suffix.error);
        }
        if (hits.near != absent) {
            auto const& x = index[hits.near];
            error.improve(scale*x.count,x.text,key,suffix.literal);
        }
    }

    Path const& noisy(Weight k) const {
        return error.count > literal.count*k ? error : literal;
    }
};
}
