#pragma once

#include "phrases.hpp"
#include <sstream>

namespace emission::phrases {
struct Group {
    Text id;
    std::vector<Instance> cases;
};

inline std::vector<Group> groups(language::Path const& path) {
    std::ifstream f(path);
    Text line,id;
    std::vector<Group> result;
    std::getline(f,line);
    while (std::getline(f,line)) {
        std::istringstream in(line);
        Instance q;
        if (!(in>>id>>q.shortText>>q.longText>>q.canonical>>q.costs>>q.stock>>q.count))
            throw std::invalid_argument("Invalid placement table");
        if (result.empty() || result.back().id!=id) result.push_back({id,{}});
        result.back().cases.emplace_back(std::move(q));
    }
    if (result.empty()) throw std::invalid_argument("Expected placement groups");
    return result;
}

}
