#include "clues.hpp"
#include "reverse.hpp"

#include <iostream>

namespace {
std::string counts(history::Counts const& a) {
    auto sum = std::accumulate(a.begin(), a.end(), uint64_t{});
    return "\t" + std::to_string(sum) + "\t" + std::to_string(a[0]) + "\t" +
           std::to_string(a[1]) + "\t" + std::to_string(a[2]);
}

std::string evaluate(routes::Reading const& route, history::Catalog const& short_sets,
                     history::Catalog const& grammars) {
    auto x = in_order(read_pattern("z13").symbols, route.short_side);
    auto y = in_order(read_pattern("z32").symbols, route.long_side);
    std::string output;
    std::map<std::string, clues::Pool> subjects;
    for (auto const& [name, set] : short_sets)
        if (route.name == "direct" || name == "combined") subjects.try_emplace(name, x, set);
    for (auto const& [label, guesses] : grammars) {
        if (route.name != "direct" && label == "bare") continue;
        clues::Pool pool(y, guesses);
        for (auto const& [name, left] : subjects) {
            clues::Pairing join(left, pool);
            output += route.name + "\t" + name + "\t" + label + counts(left.local) + counts(pool.local) +
                      counts(join.pairs) + counts(join.left) + counts(join.right) + "\n";
        }
    }
    return output;
}

void exact(history::Catalog const& grammars, history::Strings const& combined) {
    auto x = read_pattern("z13"), y = read_pattern("z32");
    std::cout << "route\tgrammar\ttexts\tsignatures\tcycle_solo\tcycle_joint\tjoint_one\tjoint_two\t"
                 "exact\twithin_one\tcontrols_exact\tcontrols_one\tmax_exact\tmax_one\n";
    for (auto const& route : routes::family()) {
        auto a = Pattern(in_order(x.symbols, route.short_side));
        auto b = Pattern(in_order(y.symbols, route.long_side));
        history::Index changed(a.symbols, history::strict(a.symbols, combined), false);
        for (auto const& [label, guesses] : grammars) {
            if (route.name != "direct" && label == "bare") continue;
            auto texts = history::strict(b.symbols, guesses);
            history::Strings keys;
            history::Counts solo{}, joint{};
            for (auto const& text : texts) {
                keys.insert(history::signature(b.symbols, text));
                auto cost = minimum_breaks(a, b, text);
                ++solo[cost.alone];
                ++joint[cost.joint];
            }
            auto real = changed.assess(b.symbols, texts, coupling::shared);
            history::Counts ge{}, high{};
            for (auto const& labels : history::placements(b.symbols)) {
                auto test = changed.assess(b.symbols, texts, labels);
                for (int i = 0; i < 2; ++i) {
                    ge[i] += test[i] >= real[i];
                    high[i] = std::max(high[i], test[i]);
                }
            }
            std::cout << route.name << '\t' << label << '\t' << texts.size() << '\t' << keys.size() << '\t'
                      << solo[0] << '\t' << joint[0] << '\t' << joint[1] << '\t' << joint[2] << '\t'
                      << real[0] << '\t' << real[1] << '\t' << ge[0] << '\t' << ge[1] << '\t'
                      << high[0] << '\t' << high[1] << '\n';
        }
    }
}

void masks(history::Catalog const& subjects) {
    auto x = read_pattern("z13").symbols, y = read_pattern("z32").symbols;
    history::Catalog plans;
    for (std::string tail : {"INCHES", "INCH", "RADIAN", "RADIANS", "ALONGTHERADIANS"}) {
        plans[tail] = clues::suffix(tail, false);
        plans[tail + "_gap"] = clues::suffix(tail, true);
    }
    plans["both"] = clues::anchors("RADIANS", "INCHES", false);
    plans["both_end"] = clues::anchors("RADIANS", "INCHES", true);
    plans["reverse"] = clues::anchors("INCHES", "RADIANS", false);
    plans["reverse_end"] = clues::anchors("INCHES", "RADIANS", true);
    plans["postscript"] = {"RADIANSAND.INCHESALONGTHERADIANS", "RADIANSPLUSINCHESALONGTHERADIANS"};
    std::cout << "group\tclue\tmasks\tvalid\tvalid_one\tvalid_two\tshort\texact\tone\ttwo\tpairs\tp0\tp1\tp2\n";
    for (auto const& [name, guesses] : subjects) {
        clues::Pool left(x, guesses);
        for (auto const& [label, masks] : plans) {
            clues::Pool pool(y, masks);
            clues::Pairing join(left, pool);
            std::cout << name << '\t' << label << counts(pool.local) << counts(join.left) << counts(join.pairs) << '\n';
        }
    }
}
}

int main(int argc, char** argv) {
    if (argc != 3) return 1;
    auto subjects = history::short_sets(argv[1]);
    subjects["mascot"] = {"ALFREDENEUMAN"};
    std::string mode(argv[2]);
    if (mode == "masks") {
        masks(subjects);
        return 0;
    }
    auto grammars = clues::language();
    if (mode == "exact") {
        exact(grammars, subjects.at("combined"));
        return 0;
    }
    if (mode != "joint") return 1;
    auto methods = routes::family();
    std::vector<std::string> output(methods.size());
    #pragma omp parallel for schedule(dynamic, 1)
    for (size_t i = 0; i < methods.size(); ++i) output[i] = evaluate(methods[i], subjects, grammars);
    std::cout << "route\tgroup\tgrammar";
    for (std::string k : {"short", "long", "pairs", "left", "right"})
        std::cout << '\t' << k << '\t' << k << "_exact\t" << k << "_one\t" << k << "_two";
    std::cout << '\n';
    for (auto const& result : output) std::cout << result;
}
