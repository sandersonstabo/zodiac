#include "validation.hpp"

#include <iomanip>
#include <iostream>
#include <map>

namespace {
struct Item {
    std::string design;
    Fragment fragment;
};

std::vector<Item> tasks(Reading const& reading, int width) {
    std::mt19937_64 generator(20261215 + width);
    std::vector<Item> items;
    for (size_t i = 0; i + width <= reading.size(); ++i) {
        auto f = reading.window(i, width);
        items.push_back({"actual", f});
        if (auto signs = trials::plant(f.literal, generator)) {
            f.cipher = *signs;
            items.push_back({"profile", f});
        }
    }
    return items;
}

void coverage(std::string code, int width, language::Sources const& source, Reading const& reference) {
    using Pool = std::unordered_set<std::string_view>;
    std::vector<Fragment> answers;
    for (size_t i = 0; i + width <= reference.size(); ++i) answers.push_back(reference.window(i, width));
    auto peer = read_solution(code == "z408" ? "z340" : "z408");
    language::Documents backup{peer.window(0, peer.size()).literal};
    Pool keys, any;
    for (auto const& answer : answers) {
        keys.insert(answer.literal);
        keys.insert(answer.conventional);
    }
    auto total = [&](std::string_view label, Pool const& hits) {
        int literal = 0, normalized = 0, either = 0;
        for (auto const& answer : answers) {
            bool l = hits.contains(answer.literal);
            bool n = hits.contains(answer.conventional);
            literal += l;
            normalized += n;
            either += l || n;
        }
        std::cout << code << '\t' << width << '\t' << label << '\t' << answers.size() << '\t'
                  << literal << '\t' << normalized << '\t' << either << '\n';
    };
    auto scan = [&](std::string_view label, language::Documents const& docs) {
        Pool hits;
        for (std::string_view text : docs)
            for (int n = width - 1; n <= width + 1; ++n)
                for (size_t i = 0; i + n <= text.size(); ++i) {
                    auto span = text.substr(i, n);
                    if (keys.contains(span)) hits.insert(span);
                }
        total(label, hits);
        any.insert(hits.begin(), hits.end());
    };
    scan("train", source.train);
    scan("held", source.held);
    scan("letters", source.letters);
    scan("other_cipher", backup);
    total("early_union", any);
    scan("later", source.later);
    total("all", any);
}

void benchmark(std::string code, int width, std::string pool_name, language::Documents const& docs,
               language::Mixture const& model, std::vector<Item> const& items) {
    auto pool = trials::choices(docs, model, width, pool_name == "brown" ? 8192 : 0);
    auto exact = std::ranges::count_if(pool, [&](auto const& c) { return c.guess.size() == size_t(width); });
    std::vector<std::array<validation::Ranking, 2>> ranks(items.size());
    #pragma omp parallel for schedule(dynamic, 4)
    for (size_t i = 0; i < items.size(); ++i) {
        auto const& f = items[i].fragment;
        Repeats pattern(f.cipher);
        ranks[i][0] = validation::evaluate(pattern, f.literal, model, pool);
        ranks[i][1] = f.conventional == f.literal ? ranks[i][0]
            : validation::evaluate(pattern, f.conventional, model, pool);
    }
    std::map<std::pair<std::string, std::string>, validation::Metrics> metrics;
    for (size_t i = 0; i < items.size(); ++i) {
        metrics[{items[i].design, "literal"}].add(ranks[i][0]);
        metrics[{items[i].design, "normalized"}].add(ranks[i][1]);
        if (items[i].fragment.edits) metrics[{items[i].design, "changed"}].add(ranks[i][1]);
    }
    for (auto const& [key, result] : metrics) {
        for (size_t i = 0; i < validation::labels.size(); ++i) {
            auto const& s = result.summaries[i];
            auto size = validation::gaps_allowed(i) ? pool.size() : exact;
            std::cout << code << '\t' << width << '\t' << pool_name << '\t' << key.first << '\t' << key.second
                      << '\t' << validation::labels[i] << '\t' << size << '\t' << s.total << '\t' << s.eligible
                      << '\t' << s.first << '\t' << s.ten << '\t' << s.hundred << '\t' << s.median()
                      << '\t' << s.competitors / s.total << '\t' << s.reciprocal / s.total << '\n';
        }
    }
    std::cout.flush();
}
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3) return 1;
    language::Sources source(argv[1]);
    if (argc == 3) {
        if (std::string_view(argv[2]) != "--coverage") return 1;
        std::cout << "cipher\twidth\tpool\ttrials\tliteral\tnormalized\teither\n";
        for (std::string code : {"z408", "z340"})
            for (int width : {13, 32}) coverage(code, width, source, read_solution(code));
        return 0;
    }
    language::Model english(source.train), author(source.letters);
    std::cout << std::setprecision(8)
              << "cipher\twidth\tpool\tdesign\tanswer\tmethod\tdecoys\ttrials\teligible\tfirst\ttop10\ttop100"
                 "\tmedian_rank_or_0\tmean_compatible_decoys\tmean_reciprocal_rank\n";
    for (std::string code : {"z408", "z340"}) {
        auto reading = read_solution(code);
        auto other = read_solution(code == "z408" ? "z340" : "z408");
        language::Model peer({other.window(0, other.size()).literal});
        language::Mixture mixture{english, author, peer};
        for (int width : {13, 32}) {
            auto items = tasks(reading, width);
            benchmark(code, width, "brown", source.held, mixture, items);
            benchmark(code, width, "letters", source.later, mixture, items);
        }
    }
}
