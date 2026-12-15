#pragma once

#include "trials.hpp"

#include <cmath>

namespace validation {
inline constexpr std::array labels{"exact", "one", "two", "gap", "sound", "author", "peer", "strict_author", "strict_peer",
                                    "contrast", "contrast_gap", "contrast_exact", "contrast_peer", "contrast_peer_gap"};
using Values = std::array<double, labels.size()>;
inline constexpr double excluded = -std::numeric_limits<double>::infinity();

inline Values values(language::Scores scores, slips::Cost cost, bool gap) {
    double flat = 6 * cost.errors;
    auto e = scores.english;
    auto c = cost.errors;
    auto author_signal = scores.author - e;
    auto peer_signal = scores.peer - e;
    return {
        !c ? e : excluded,
        !gap && c <= 1 ? e - flat : excluded,
        !gap && c <= 2 ? e - flat : excluded,
        c <= 2 ? e - flat : excluded,
        c <= 2 ? e - cost.penalty() : excluded,
        c <= 2 ? scores.author - cost.penalty() : excluded,
        c <= 2 ? scores.peer - cost.penalty() : excluded,
        !c ? scores.author : excluded,
        !c ? scores.peer : excluded,
        !gap && c <= 2 ? author_signal - cost.penalty() : excluded,
        c <= 2 ? author_signal - cost.penalty() : excluded,
        !c ? author_signal : excluded,
        !gap && c <= 2 ? peer_signal - cost.penalty() : excluded,
        c <= 2 ? peer_signal - cost.penalty() : excluded
    };
}

inline bool gaps_allowed(size_t method) {
    return (method >= 3 && method <= 6) || method == 10 || method == 13;
}

struct Rank {
    int compatible{};
    int better{};
    int equal{};
    bool eligible{};
    double position() const { return eligible ? 1.0 + better + 0.5 * equal : 0.; }
};

using Ranking = std::array<Rank, labels.size()>;

inline Ranking evaluate(Repeats const& pattern, std::string const& answer, language::Mixture const& mixture,
                        std::vector<trials::Candidate> const& pool) {
    auto target = values(mixture.score(answer, pattern.length), slips::evaluate(pattern, answer),
                         pattern.length != answer.size());
    Ranking ranking{};
    for (size_t i = 0; i < labels.size(); ++i) ranking[i].eligible = std::isfinite(target[i]);
    for (auto const& candidate : pool) {
        if (candidate.guess == answer) continue;
        auto cost = slips::evaluate(pattern, candidate.guess);
        if (cost.errors > 2) continue;
        auto scores = values(candidate.scores, cost, pattern.length != candidate.guess.size());
        for (size_t i = 0; i < labels.size(); ++i) {
            if (!std::isfinite(scores[i])) continue;
            ++ranking[i].compatible;
            if (scores[i] > target[i] + 1e-9) ++ranking[i].better;
            else if (std::abs(scores[i] - target[i]) <= 1e-9) ++ranking[i].equal;
        }
    }
    return ranking;
}

struct Summary {
    int total{}, eligible{}, first{}, ten{}, hundred{};
    double competitors{}, reciprocal{};
    std::vector<double> positions;

    void add(Rank rank) {
        ++total;
        competitors += rank.compatible;
        auto where = rank.position();
        positions.push_back(rank.eligible ? where : -1.);
        if (!rank.eligible) return;
        ++eligible;
        first += where == 1;
        ten += where <= 10;
        hundred += where <= 100;
        reciprocal += 1. / where;
    }

    double median() const {
        auto ranks = positions;
        std::ranges::sort(ranks);
        int index = eligible - 1 - total / 2;
        if (index < 0) return 0;
        return ranks[ranks.size() - 1 - index];
    }
};

struct Metrics {
    std::array<Summary, labels.size()> summaries;
    void add(Ranking const& ranking) {
        for (size_t i = 0; i < labels.size(); ++i) summaries[i].add(ranking[i]);
    }
};
}
