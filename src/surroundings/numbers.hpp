#pragma once

#include "boxes.hpp"
#include <string_view>

namespace surroundings {
constexpr auto numbers=std::to_array<std::string_view>({
    "ZERO","ONE","TWO","THREE","FOUR","FIVE","SIX","SEVEN","EIGHT","NINE",
    "TEN","ELEVEN","TWELVE","THIRTEEN","FOURTEEN","FIFTEEN","SIXTEEN","SEVENTEEN",
    "EIGHTEEN","NINETEEN","TWENTY","THIRTY","FORTY","FIFTY","SIXTY","SEVENTY",
    "EIGHTY","NINETY","HUNDRED"
});

struct Ends {
    Bits hits{},neighbors{};
    Size exact{},edited{};
};

inline Ends suffixes(Cells const& cells,unsigned start,unsigned width) {
    Ends value{};
    std::array<Size,20> prefix;
    prefix[0]=1;
    for (unsigned q=0;q<width;++q)
        prefix[q+1]=prefix[q]*std::popcount(cells[start+q]);
    for (unsigned j=0;j<numbers.size();++j) {
        auto word=numbers[j];
        if (word.size()>width) continue;
        unsigned at=width-word.size(),miss=0,alternatives=0;
        for (unsigned p=0;p<word.size();++p) {
            Bits mask=cells[start+at+p];
            unsigned n=std::popcount(mask);
            if (mask&letter(word[p])) alternatives+=n-1;
            else if (!miss) miss=n;
            else {
                miss=0;
                alternatives=0;
                at=20;
                break;
            }
        }
        if (at==20) continue;
        if (!miss) {
            value.hits|=Bits{1}<<j;
            value.exact+=prefix[at];
        }
        unsigned substitutions=miss?miss:alternatives;
        if (substitutions) {
            value.neighbors|=Bits{1}<<j;
            value.edited+=prefix[at]*substitutions;
        }
    }
    return value;
}

struct Witnesses {
    Size count{};
    std::array<Bits,numbers.size()> pairs{};

    void insert(Bits first,Bits second) {
        if (second) each(first,[&](unsigned j){ pairs[j]|=second; });
    }

    unsigned total() const {
        unsigned n=0;
        for (auto set:pairs) n+=std::popcount(set);
        return n;
    }
};

struct NumberPairs {
    Witnesses exact,edited;
    void add(Cells const& cells,Parts const& lengths) {
        auto a=suffixes(cells,0,lengths[0]);
        if (!a.exact && !a.edited) return;
        auto b=suffixes(cells,lengths[0],lengths[1]);
        if (!b.exact && !b.edited) return;
        Size last=1;
        for (unsigned i=lengths[0]+lengths[1];i<cells.size();++i)
            last*=std::popcount(cells[i]);
        exact.count+=last*a.exact*b.exact;
        edited.count+=last*(a.edited*b.exact+a.exact*b.edited);
        exact.insert(a.hits,b.hits);
        edited.insert(a.hits,b.neighbors);
        edited.insert(a.neighbors,b.hits);
    }
};
}
