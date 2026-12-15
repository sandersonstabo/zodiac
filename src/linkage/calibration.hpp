#pragma once

#include "relocate.hpp"
#include "scenarios.hpp"

namespace linkage {

inline std::vector<std::string> batches(std::string_view sequence, uint64_t seed) {
    auto sets = triples(sequence);
    auto true_set = std::ranges::find(sets,signature);
    if (true_set == sets.end()) throw std::invalid_argument("True arrangement unavailable");
    sets.erase(true_set);
    std::mt19937_64 gen(seed);
    ::trials::mix(sets,gen);
    sets.insert(sets.begin(),std::string(signature));
    return sets;
}

struct Rank {
    int rivals{};
    int same_sites{};
    int pilot{};
    int groups{};
    double truth{}, closest{1e99};
    double first_moment{}, second_moment{};

    void record(std::array<double,6> const& scores, int sample) {
        int hits = 0;
        if (!groups) truth = scores[0];
        for (size_t j = groups ? 0 : 1; j < scores.size(); ++j) {
            hits += scores[j] >= truth;
            closest = std::min(closest,std::abs(scores[j]-truth)/truth);
        }
        if (groups == 0) same_sites = hits;
        else if (groups <= sample) {
            ++pilot;
            first_moment += hits;
            second_moment += hits*hits;
        }
        rivals += hits;
        ++groups;
    }

    double estimate(int population) const {
        return 1 + same_sites + (population-1)*first_moment/pilot;
    }

    double error(int population) const {
        auto n = double(population-1);
        auto variance = (second_moment-first_moment*first_moment/pilot)/(pilot-1);
        return std::sqrt(std::max(0.0,n*(n-pilot)*variance/pilot));
    }
};

struct Comparison {
    Rank full, diverse;
    double minimum_norm{1e300}, maximum_norm{};
    uint64_t work{};

    void observe(Weights const& votes, int sample, double norm, uint64_t cost) {
        minimum_norm = std::min(minimum_norm,norm);
        maximum_norm = std::max(maximum_norm,norm);
        work += cost;
        if (minimum_norm <= 0 || maximum_norm/minimum_norm > 1.000000001)
            throw std::runtime_error("Inconsistent normalization");
        std::array<double,6> total{}, broad{};
        for (size_t i = 0; i < assignments.size(); ++i) {
            for (unsigned count = 1; count <= 5; ++count) total[i] += votes[count][i];
            broad[i] = votes[4][i] + votes[5][i];
        }
        full.record(total,sample);
        diverse.record(broad,sample);
    }

    bool resolved(int pilot, int cutoff, int population) const {
        return full.groups == population || (full.groups > pilot && full.rivals >= cutoff);
    }
};

}
