#pragma once

#include "thresholds.hpp"
#include <map>

namespace shortwords {
using Sites = uint64_t;

enum class Edit { exact, replace, omit, insert, swap };

struct Variant {
    Edit edit;
    std::string site;
    std::string radians, inches;

    units::Layout positions(units::Layout data) const {
        data.positions = {units::align_masks(data.y.size(),radians,inches),
                          units::align_masks(data.y.size(),inches,radians)};
        return data;
    }
};

inline auto variants() {
    std::vector<Variant> rows{{Edit::exact,"none","RADIANS","INCHES"}};
    for (auto op : {Edit::replace,Edit::omit,Edit::insert,Edit::swap}) {
        for (bool r : {true,false}) {
            std::string target = r ? "RADIANS" : "INCHES";
            bool pair = op==Edit::insert || op==Edit::swap;
            for (unsigned i = 0; i+pair < target.size(); ++i) {
                auto site = std::string(1,r ? 'R' : 'I')+std::to_string(i+1);
                auto changed = target;
                switch (op) {
                    case Edit::exact: break;
                    case Edit::replace: changed[i] = '.'; break;
                    case Edit::omit: changed.erase(i,1); break;
                    case Edit::insert: changed.insert(i+1,1,'.'); break;
                    case Edit::swap: std::swap(changed[i],changed[i+1]); break;
                }
                rows.push_back({op,site,r ? changed : "RADIANS",r ? "INCHES" : changed});
            }
        }
    }
    if (rows.size()>64) throw std::length_error("Too many edits");
    return rows;
}

struct Marked {
    Domain box;
    Sites marks;
};

inline Domain intersection(Domain left, Domain const& right) {
    for (size_t i = 0; i < left.size(); ++i) left[i] &= right[i];
    return left;
}

inline bool covered(Domain const& a, Domain const& b) {
    return intersection(a,b)==a;
}

inline std::vector<Marked> divide(std::map<Domain,Sites> const& requirements) {
    std::vector<Marked> rows;
    for (auto const& [d,marks] : requirements) rows.push_back({d,marks});
    std::ranges::sort(rows,[](Marked const& a, Marked const& b) {
        return volume(a.box)>volume(b.box);
    });
    std::map<Sites,std::vector<Domain>> segments;
    auto walk = [&](auto const& self, Domain const& d, Sites bits, std::vector<Marked> const& relevant) -> void {
        for (auto const& r : relevant)
            if (covered(d,r.box)) bits |= r.marks;
        std::vector<Marked> rest;
        for (auto const& r : relevant)
            if ((r.marks&~bits) && volume(intersection(d,r.box)))
                rest.push_back(r);
        if (rest.empty()) {
            segments[bits].push_back(d);
            return;
        }
        Domain yes = intersection(d,rest.front().box);
        unsigned axis = 0;
        while (d[axis]==yes[axis]) ++axis;
        Domain a = d, b = d;
        a[axis] = yes[axis];
        b[axis] ^= yes[axis];
        self(self,a,bits,rest);
        self(self,b,bits,rest);
    };
    walk(walk,Domain{alphabet,alphabet,alphabet,alphabet},0,rows);
    std::vector<Marked> result;
    for (auto& [marks,boxes] : segments) {
        combine(boxes);
        for (auto const& d : boxes) result.push_back({d,marks});
    }
    return result;
}

struct SitesIndex {
    units::Layout layout;
    Converter converter;
    std::vector<Variant> words = variants();
    std::vector<std::vector<Marked>> ranges;

    explicit SitesIndex(units::Layout data) : layout(std::move(data)),
        converter(layout,units::Forms(layout)), ranges(fields) {
        std::map<Rule,Sites> paths;
        for (unsigned j = 0; j < words.size(); ++j) {
            units::Forms source(words[j].positions(layout));
            for (auto const& r : compress(converter,source,0)) paths[r] |= Sites{1}<<j;
        }
        #pragma omp parallel for schedule(dynamic,8)
        for (unsigned j = 0; j < fields; ++j) {
            auto v = converter.point(j);
            auto outer = converter.examples.back();
            if ((v[2]!=outer && (v[0]==v[2] || v[1]==v[2] || v[2]==v[3])) ||
                (v[0]!=outer && v[0]==v[1])) continue;
            std::map<Domain,Sites> active;
            for (auto const& [r,marks] : paths)
                if (applies(r,v)) active[Domain{r[4],r[5],r[6],r[7]}] |= marks;
            ranges[j] = divide(active);
        }
    }

    template<typename Emit>
    void each(Values const& v, Domain const& d, Emit const& emit) const {
        uint64_t seen = 0;
        for (auto const& entry : ranges[converter.code(v)]) {
            auto part = intersection(d,entry.box);
            if (auto n = volume(part)) {
                emit(part,entry.marks);
                seen += n;
            }
        }
        if (seen!=volume(d)) throw std::logic_error("Lost readings at an edit site");
    }
};
}
