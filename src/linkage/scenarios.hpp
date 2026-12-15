#pragma once

#include "../planted.hpp"
#include "order.hpp"

namespace linkage {

struct Scenario {
    std::string code;
    size_t index;
    std::string x,y,other;
};

inline std::vector<Scenario> trials() {
    std::vector<Scenario> out;
    out.push_back({"observed",0,read_pattern("z13").symbols,read_pattern("z32").symbols,""});
    for (std::string code : {"z408","z340"}) {
        size_t k = 0;
        for (auto const& pair : planted::trials_for(read_solution(code))) {
            out.push_back({code,++k,pair.short_part.cipher,pair.long_part.cipher,pair.independent});
        }
    }
    return out;
}

struct Slot {
    uint32_t a,b,c;
    bool operator==(Slot const&) const = default;
};

struct Sites {
    std::string sequence, capitals;
    std::vector<uint32_t> at, precedes;
    std::vector<Slot> assignments;
    size_t direct{};

    explicit Sites(std::string const& signs) : sequence(signs) {
        if (signs.size() > 64) throw std::invalid_argument("More than 64 positions");
        for (char c : signs)
            if (uppercase(c) && std::ranges::count(signs,c) == 1) capitals += c;
        std::ranges::sort(capitals);
        if (capitals.find('A') == capitals.npos || capitals.find('E') == capitals.npos ||
            capitals.find('M') == capitals.npos || std::ranges::count(signs,'[') != 1 ||
            std::ranges::count(signs,'z') != 1) throw std::invalid_argument("Anchors must occur once");
        for (auto c : "[z" + capitals) at.push_back(static_cast<uint32_t>(signs.find(c)));
        for (char c : signs) precedes.push_back(static_cast<uint32_t>(signs.find(c)));
        for (uint32_t a = 2; a < at.size(); ++a)
            for (uint32_t b = 2; b < at.size(); ++b)
                for (uint32_t c = 2; c < at.size(); ++c)
                    if (a != b && b != c && a != c) assignments.push_back({a,b,c});
        for (size_t j = 0; j < assignments.size(); ++j)
            if (labels(j) == signature) direct = j;
    }

    std::string labels(size_t j) const {
        auto [a,b,c] = assignments.at(j);
        return std::string{'[','z',capitals[a-2],capitals[b-2],capitals[c-2]};
    }
};

}
