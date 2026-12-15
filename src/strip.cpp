#include "strip.hpp"
#include "reuse.hpp"

#include <iostream>

namespace {
void check_masks(strip::Layout const& grid, std::string const& dir) {
    auto grammars = clues::language();
    grammars["units"] = clues::anchors("RADIANS", "INCHES", false);
    grammars["opposite"] = clues::anchors("INCHES", "RADIANS", false);
    grammars["ending"] = clues::anchors("RADIANS", "INCHES", true);
    grammars["published"] = history::select(dir + "/direct.tsv", 1, 32, 0);
    std::cout << "kind\tbank\twidth\ttotal\tbest\tat_best\texact\tone\ttwo\n";
    auto count = [&](std::string const& kind, std::string const& sign, std::string const& name, auto const& words) {
        Repeats repeats(sign);
        std::map<size_t, std::map<int, size_t>> hist;
        for (auto const& text : words) ++hist[text.size()][strip::minimum(repeats, text)];
        for (auto& [n, scores] : hist) {
            size_t total = 0;
            for (auto const& pair : scores) total += pair.second;
            auto [best, number] = *scores.begin();
            std::cout << kind << '\t' << name << '\t' << n << '\t' << total << '\t' << best << '\t' << number
                      << '\t' << scores[0] << '\t' << scores[1] << '\t' << scores[2] << '\n';
        }
    };
    for (auto const& [name, texts] : grammars) {
        count("rows", grid.folded, name, texts);
        count("strip", grid.linked, name, texts);
    }
    for (auto const& [name, texts] : history::short_sets(dir)) count("short", grid.merged, name, texts);
}

void leave_out(strip::Layout const& grid) {
    std::cout << "omitted\tstart\tactual\tpositions\n";
    for (char withheld : coupling::shared) {
        for (auto offset : strip::offsets(grid.x, grid.slots, withheld)) {
            std::cout << withheld << '\t' << offset + 1 << '\t' << grid.y.find(withheld) + 1 << '\t';
            bool first = true;
            for (size_t pos = 0; pos < grid.slots.size(); ++pos) {
                char candidate = grid.slots[pos];
                if (candidate != withheld && coupling::shared.find(candidate) != std::string_view::npos) continue;
                if (grid.x[(offset + pos) % grid.x.size()] == withheld) {
                    if (!first) std::cout << ',';
                    std::cout << grid.y.find(candidate) + 1;
                    first = false;
                }
            }
            std::cout << '\n';
        }
    }
}

struct Best {
    int value = factors::impossible;
    std::string text;
};

void assigned(strip::Layout const& grid, std::string const& dir) {
    language::Sources docs(dir);
    language::Logs model(language::Model(docs.train), language::Model(docs.letters));
    auto candidates = strip::alphabets(grid.slots);
    auto columns = history::placements(grid.y);
    std::vector<std::array<Best, 2>> best(columns.size());
    #pragma omp parallel for schedule(dynamic, 1)
    for (size_t i = 0; i < columns.size(); ++i) {
        factors::Solver solver;
        for (auto const& alphabet : candidates) {
            auto mask = strip::translate(grid.x, columns[i], alphabet);
            auto profile = solver.solve(mask, model);
            auto score = *std::max_element(profile.begin(), profile.end());
            auto hook = std::distance(profile.begin(), std::max_element(profile.begin(), profile.end()));
            for (int k = alphabet == grid.slots ? 0 : 1; k < 2; ++k) {
                auto& current = best[i][k];
                if (score > current.value) current = {score, reuse::complete(mask, hook, model)};
            }
        }
    }
    auto real = std::ranges::find(columns, coupling::shared);
    if (real == columns.end()) throw std::logic_error("Missing real placement");
    auto selected = best[real - columns.begin()];
    std::cout << "orders\tbest\tlog_units\tge\ttotal\n";
    for (int k = 0; k < 2; ++k) {
        size_t count = 0;
        for (auto const& pair : best) count += pair[k].value >= selected[k].value;
        std::cout << (k ? candidates.size() : 1) << '\t' << selected[k].text << '\t'
                  << selected[k].value << '\t' << count << '\t' << columns.size() << '\n';
    }
}
}

int main(int argc, char** argv) {
    if (argc != 3) return 1;
    auto x = read_pattern("z13").symbols, y = read_pattern("z32").symbols;
    auto slots = alignment::project(y, alignment::Keep::single);
    auto starts = strip::offsets(x, slots, '\0');
    if (starts.size() != 1) throw std::logic_error("Nonunique shift");
    strip::Layout grid(x, y, starts[0]);
    std::string mode(argv[2]);
    if (mode == "cost") check_masks(grid, argv[1]);
    else if (mode == "predict") leave_out(grid);
    else if (mode == "alphabet") assigned(grid, argv[1]);
    else return 1;
}
