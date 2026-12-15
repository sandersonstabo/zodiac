#pragma once
#include "../routes.hpp"

namespace reversal {
inline routes::Order end() {
    routes::Order result;
    for (auto i : reading_order("z340")) if (i >= 306) result.push_back(i-306);
    if (result.size() != 34 || routes::inverse(result) != result)
        throw std::invalid_argument("Unexpected end of route");
    return result;
}

inline routes::Order restrict_to(routes::Order const& order, unsigned first, unsigned width) {
    if (!width || width > order.size() || first > order.size()-width)
        throw std::invalid_argument("Invalid interval");
    routes::Order small;
    for (unsigned i : order)
        if (first <= i && i < first+width) small.push_back(i-first);
    if (small.size() != width || routes::inverse(small) != small)
        throw std::invalid_argument("Expected a self-inverse route");
    return small;
}

inline std::vector<std::string> copies(std::string const& printed) {
    auto order = end();
    std::vector<std::string> result{printed};
    for (unsigned i = 0; i+printed.size() <= order.size(); ++i)
        result.push_back(in_order(printed,restrict_to(order,i,printed.size())));
    return result;
}
}
