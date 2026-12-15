#include "assignment.hpp"
#include "clues.hpp"

#include <iostream>

namespace {
std::string groups_for_pairs(std::string y) {
    for (char& c : y) {
        if (c == '%') c = '#';
        if (c == 'k') c = 'P';
        if (c == 'X') c = 'T';
    }
    return y;
}

struct Summary {
    int best = 100;
    uint64_t count{};
    std::array<uint64_t, 3> near{};

    void add(int d) {
        if (d < best) {
            best = d;
            count = 0;
        }
        if (d == best) ++count;
        if (d < 3) ++near[d];
    }

    std::string report() const {
        return "\t" + std::to_string(best) + "\t" + std::to_string(count) + "\t" + std::to_string(near[0])
             + "\t" + std::to_string(near[1]) + "\t" + std::to_string(near[2]);
    }
};

std::string labels(std::string const& family, std::string const& title, std::string const& list, size_t n) {
    return family + "\t" + title + "\t" + list + "\t" + std::to_string(n);
}

std::string totals(std::string const& family, std::string const& title, std::string const& name,
                   std::string const& pattern, history::Strings const& pool) {
    assignment::Matcher match(pattern);
    Summary independent, distinct;
    for (auto const& word : pool) {
        auto cost = match.read(word);
        independent.add(cost.merged);
        distinct.add(cost.distinct);
    }
    return labels(family, title, name, pool.size()) + independent.report() + distinct.report() + "\n";
}

std::string pairs(routes::Reading const& route, history::Catalog const& grammar, history::Strings const& subjects) {
    auto raw = reuse::Messages::printed();
    auto x = in_order(raw.x, route.short_side);
    auto y = in_order(groups_for_pairs(raw.y), route.long_side);
    clues::Pool left(x, subjects);
    std::string output;
    for (auto const& [label, words] : grammar) {
        if (label == "bare" && route.name != "direct") continue;
        clues::Pool right(y, words);
        clues::Pairing join(left, right);
        output += labels(route.name, "pairs", label, words.size());
        for (auto const& hist : {right.local, join.pairs, join.left, join.right})
            for (int i = 0; i < 3; ++i) output += "\t" + std::to_string(hist[i]);
        output += "\n";
    }
    return output;
}
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3) return 1;
    auto short_sets = history::short_sets(argv[1]);
    auto grammar = clues::language();
    grammar["anchors"] = clues::anchors("RADIANS", "INCHES", false);
    grammar["ending"] = clues::anchors("RADIANS", "INCHES", true);
    grammar["published"] = history::select(std::string(argv[1]) + "/direct.tsv", 1, 32, 0);
    auto routes = routes::family();
    std::vector<std::string> output(routes.size());
    if (argc == 3) {
        if (std::string_view(argv[2]) != "--pairs") return 1;
        std::cout << "route\tmodel\tlist\tn\tright0\tright1\tright2\tjoint0\tjoint1\tjoint2\tx0\tx1\tx2\ty0\ty1\ty2\n";
        #pragma omp parallel for schedule(dynamic)
        for (size_t i = 0; i < routes.size(); ++i)
            output[i] = pairs(routes[i], grammar, short_sets.at("combined"));
    } else {
        std::cout << "route\tmodel\tlist\tn\tmin_merged\tcount_merged\tm0\tm1\tm2\tmin_distinct\tcount_distinct\td0\td1\td2\n";
        auto raw = reuse::Messages::printed();
        #pragma omp parallel for schedule(dynamic)
        for (size_t i = 0; i < routes.size(); ++i) {
            auto const& route = routes[i];
            auto x = in_order(raw.x, route.short_side);
            auto y = in_order(raw.y, route.long_side);
            for (std::string source : {"z340", "z408"}) {
                auto key = raw.known(Solution(source));
                auto pattern = groups::Partition({x, y}, key).pattern();
                if (i == 0)
                    for (auto const& [label, texts] : short_sets)
                        output[i] += totals(route.name, source, label, pattern.substr(0, 13), texts);
                for (auto const& [label, guesses] : grammar) {
                    if (i && (label == "bare" || label == "published")) continue;
                    output[i] += totals(route.name, source, label, pattern.substr(13), guesses);
                }
            }
        }
    }
    for (auto const& s : output) std::cout << s;
}
