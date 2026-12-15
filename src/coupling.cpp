#include "coupling.hpp"
#include "validation.hpp"

#include <iomanip>
#include <iostream>
#include <map>

namespace {
struct Trial {
    Fragment short_part;
    Fragment long_part;
    std::string corrupted;
    std::string independent;
    unsigned bit;
};

std::vector<Trial> trials_for(Reading const& text) {
    std::mt19937_64 random(20261215 + 13);
    std::vector<std::pair<size_t, std::string>> starts;
    for (size_t i = 0; i + 13 <= text.size(); ++i) {
        auto f = text.window(i, 13);
        if (auto cipher = trials::plant(f.literal, random)) starts.emplace_back(i, *cipher);
    }
    std::vector<Trial> trials;
    for (auto const& [i, cipher] : starts) {
        auto x = text.window(i, 13);
        x.cipher = cipher;
        auto signature = trials::signature(x.cipher, x.literal);
        std::vector<size_t> choices;
        for (size_t j = 0; j + 32 <= text.size(); ++j)
            if (i + 13 <= j || j + 32 <= i) choices.push_back(j);
        trials::mix(choices, random);
        for (auto j : choices) {
            auto y = text.window(j, 32);
            auto right = trials::plant(y.literal, random, signature);
            if (!right) continue;
            y.cipher = *right;
            auto slot = random() % 5;
            auto index = y.cipher.find(coupling::shared[slot]);
            std::vector<size_t> swaps;
            for (size_t k = 0; k < y.cipher.size(); ++k) {
                char c = y.cipher[k];
                if (coupling::shared.find(c) == std::string_view::npos && y.literal[k] != y.literal[index]
                    && std::ranges::count(y.cipher, c) == 1) swaps.push_back(k);
            }
            if (swaps.empty()) continue;
            auto corrupted = y.cipher;
            std::swap(corrupted[index], corrupted[swaps[random() % swaps.size()]]);
            auto independent = trials::plant(y.literal, random).value();
            trials.push_back({x, y, corrupted, independent, 1U << slot});
            break;
        }
    }
    return trials;
}

struct Option {
    coupling::Evidence evidence;
    language::Scores scores;
};

struct Choices {
    Option answer;
    std::array<std::vector<Option>, 3> distractors;
};

Choices filter(coupling::Layout const& layout, std::vector<trials::Candidate> const& pool,
               std::string const& correct, language::Mixture const& model, int width) {
    Choices choices{{layout.read(correct), model.score(correct, width)}, {}};
    for (auto const& row : pool) {
        if (row.guess == correct) continue;
        auto info = layout.read(row.guess);
        if (info.minimum < coupling::beyond)
            choices.distractors[info.minimum].push_back({std::move(info), row.scores});
    }
    return choices;
}

inline constexpr std::array methods{"exact", "one", "two", "gap", "author", "contrast", "staged", "staged_gap"};
using Scores = std::array<double, methods.size()>;
using Ranks = std::array<validation::Rank, methods.size()>;

Scores scores(Option const& x, Option const& y, int errors) {
    auto a = x.scores.author + y.scores.author;
    auto e = x.scores.english + y.scores.english;
    double uniform = e - 6 * errors;
    auto gap = x.evidence.gap || y.evidence.gap;
    auto absent = validation::excluded;
    if (errors > 2) {
        Scores result;
        result.fill(absent);
        return result;
    }
    return {!errors ? e : absent,
            !gap && errors <= 1 ? uniform : absent,
            !gap ? uniform : absent,
            uniform,
            a - 6 * errors,
            a - e - 6 * errors,
            !gap ? a - 1000 * errors : absent,
            a - 1000 * errors};
}

Ranks rank_pairs(Choices const& short_set, Choices const& long_set, unsigned mask) {
    auto const& left = short_set.answer;
    auto const& right = long_set.answer;
    auto truth = scores(left, right, coupling::distance(left.evidence, right.evidence, mask));
    Ranks ranks{};
    for (size_t k = 0; k < methods.size(); ++k) ranks[k].eligible = std::isfinite(truth[k]);
    auto visit = [&](Option const& x, Option const& y) {
        int cost = coupling::distance(x.evidence, y.evidence, mask);
        if (cost > 2) return;
        auto s = scores(x, y, cost);
        for (size_t k = 0; k < methods.size(); ++k) {
            if (!std::isfinite(s[k])) continue;
            ++ranks[k].compatible;
            if (s[k] > truth[k] + 1e-9) ++ranks[k].better;
            else if (std::abs(s[k] - truth[k]) <= 1e-9) ++ranks[k].equal;
        }
    };
    auto scan = [&](Option const& x) {
        for (int j = 0; j + x.evidence.minimum <= 2; ++j)
            for (auto const& y : long_set.distractors[j]) visit(x, y);
    };
    scan(left);
    for (auto const& bucket : short_set.distractors)
        for (auto const& x : bucket) {
            if (x.evidence.minimum + right.evidence.minimum <= 2) visit(x, right);
            scan(x);
        }
    return ranks;
}

using Key = std::pair<std::string, std::string>;
using Records = std::map<Key, Ranks>;

Records evaluate(Trial const& t, std::vector<trials::Candidate> const& short_pool,
                 std::vector<trials::Candidate> const& long_pool, language::Mixture const& model) {
    auto const& x = t.short_part;
    auto const& y = t.long_part;
    Records records;
    for (bool normalize : {false, true}) {
        auto left = filter(coupling::Layout(x.cipher), short_pool, normalize ? x.conventional : x.literal, model, 13);
        auto long_options = [&](std::string_view cipher) {
            return filter(coupling::Layout(cipher), long_pool, normalize ? y.conventional : y.literal, model, 32);
        };
        auto right = long_options(y.cipher);
        auto save = [&](std::string const& name, Choices const& options, unsigned mask) {
            records[{normalize ? "normalized" : "literal", name}] = rank_pairs(left, options, mask);
        };
        save("separate", right, 0);
        save("shared", right, 31);
        save("four", right, 31 ^ t.bit);
        save("one_wrong", long_options(t.corrupted), 31);
        save("independent", long_options(t.independent), 31);
    }
    return records;
}

void run(std::string const& code, std::string_view pool, language::Documents const& documents,
         language::Mixture const& mixture, std::vector<Trial> const& trials) {
    auto count = pool == "brown" ? 8192 : 0;
    auto small = trials::choices(documents, mixture, 13, count);
    auto large = trials::choices(documents, mixture, 32, count);
    std::vector<Records> results(trials.size());
    #pragma omp parallel for schedule(dynamic, 1)
    for (size_t i = 0; i < trials.size(); ++i)
        results[i] = evaluate(trials[i], small, large, mixture);
    std::map<Key, std::array<validation::Summary, methods.size()>> combined;
    for (auto const& records : results)
        for (auto const& [key, ranks] : records)
            for (size_t k = 0; k < methods.size(); ++k) combined[key][k].add(ranks[k]);
    for (auto const& [key, summaries] : combined) {
        for (size_t k = 0; k < methods.size(); ++k) {
            auto const& s = summaries[k];
            std::cout << code << '\t' << pool << '\t' << key.first << '\t' << key.second << '\t' << methods[k]
                      << '\t' << s.total << '\t' << s.eligible << '\t' << s.first << '\t' << s.ten << '\t'
                      << s.hundred << '\t' << s.median() << '\t' << s.competitors / s.total << '\t'
                      << s.reciprocal / s.total << '\n';
        }
    }
    std::cout.flush();
}

int assess(std::string_view x, std::string_view y) {
    if (x.size() < 12 || x.size() > 14 || y.size() < 31 || y.size() > 33) return 1;
    auto small = coupling::Layout(read_pattern("z13").symbols).read(x);
    auto large = coupling::Layout(read_pattern("z32").symbols).read(y);
    std::cout << "shared_signs\tminimum_edits_capped_at_3\n";
    for (unsigned mask = 0; mask <= 31; ++mask) {
        std::string signs;
        for (size_t i = 0; i < 5; ++i)
            if ((mask >> i) & 1U) signs += coupling::shared[i];
        std::cout << (signs.empty() ? "none" : signs) << '\t' << coupling::distance(small, large, mask) << '\n';
    }
    return 0;
}
}

int main(int argc, char** argv) {
    if (argc == 3) return assess(argv[1], argv[2]);
    if (argc != 2) return 1;
    language::Sources source(argv[1]);
    language::Model english(source.train), author(source.letters);
    std::cout << std::setprecision(9)
              << "cipher\tpool\tanswer\tlink\tmethod\ttrials\teligible\tfirst\ttop10\ttop100"
                 "\tmedian_rank_or_0\tmean_compatible_decoys\tmean_reciprocal_rank\n";
    for (std::string code : {"z408", "z340"}) {
        auto text = read_solution(code);
        auto other = read_solution(code == "z408" ? "z340" : "z408");
        language::Model peer({other.window(0, other.size()).literal});
        language::Mixture mixture{english, author, peer};
        auto trials = trials_for(text);
        run(code, "brown", source.held, mixture, trials);
        run(code, "letters", source.later, mixture, trials);
    }
}
