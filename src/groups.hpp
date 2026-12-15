#pragma once

#include "reuse.hpp"

#include <random>

#if defined(__AVX512F__)
#include <immintrin.h>
#endif

namespace groups {
inline constexpr int width = 45;
inline constexpr int absent = 31;
using Key = std::array<int, 32>;

struct Partition {
    std::array<uint8_t, width> labels{};
    int known{}, extra{};

    Partition(reuse::Messages const& input, reuse::Key const& table) {
        if (input.x.size() != 13 || input.y.size() != 32) throw std::invalid_argument("Need a message pair");
        std::array<int, 128> by_letter, by_sign;
        by_letter.fill(-1);
        by_sign.fill(-1);
        size_t i = 0;
        for (unsigned char c : input.x + input.y) {
            auto v = table.at(c);
            auto& id = v ? by_letter.at(v) : by_sign.at(c);
            if (v && !uppercase(v)) throw std::invalid_argument("Invalid source letter");
            if (id < 0) id = v ? known++ : 26 + extra++;
            if (id >= absent) throw std::invalid_argument("Too many free signs");
            labels[i++] = static_cast<uint8_t>(id);
        }
    }

    std::string text(Key const& key) const {
        std::string result;
        for (auto index : labels) result += 'A' + key.at(index);
        return result;
    }

    std::string pattern() const {
        std::string result;
        for (auto k : labels) result += k < 26 ? 'A' + k : 'a' + k - 26;
        return result;
    }
};

inline Partition plant(planted::Trial const& trial, reuse::Key const& coverage) {
    reuse::Messages signs{trial.short_part.cipher, trial.long_part.cipher};
    auto key = signs.recover({trial.short_part.literal, trial.long_part.literal});
    for (size_t i = 0; i < key.size(); ++i)
        if (!coverage[i]) key[i] = 0;
    return Partition(signs, key);
}

inline Key recover(Partition const& groups, std::string_view answer) {
    if (answer.size() != width) throw std::invalid_argument("Wrong message length");
    Key key;
    key.fill(-1);
    std::array<bool, 26> used{};
    for (int i = 0; i < width; ++i) {
        if (!uppercase(answer[i])) throw std::invalid_argument("Invalid solution letter");
        int group = groups.labels[i], next = answer[i] - 'A';
        auto& letter = key.at(group);
        if (letter >= 0 && letter != next) throw std::invalid_argument("Inconsistent assignment");
        if (group < 26 && letter < 0) {
            if (used[next]) throw std::invalid_argument("Duplicate assignment");
            used[next] = true;
        }
        letter = next;
    }
    int j = 0;
    for (int i = groups.known; i < 26; ++i) {
        while (used.at(j)) ++j;
        key[i] = j++;
    }
    std::fill(key.begin() + 26 + groups.extra, key.end(), 0);
    return key;
}

struct Table {
    std::vector<int> weights{0};
    std::array<int, 6> offsets{};

    explicit Table(language::Logs const& source) {
        for (int n = 1; n <= 5; ++n) {
            offsets[n] = static_cast<int>(weights.size());
            auto const& layer = source.table[n];
            weights.insert(weights.end(), layer.begin(), layer.end());
        }
    }

    int score(std::string_view pair) const {
        if (pair.size() != width) throw std::invalid_argument("Wrong message lengths");
        int total = 0, code = 0;
        for (int i = 0; i < width; ++i) {
            int at = i < 13 ? i : i - 13;
            if (!at) code = 0;
            if (!uppercase(pair[i])) throw std::invalid_argument("Unexpected plaintext");
            code = code % factors::power[4] * 26 + (pair[i] - 'A');
            total += weights[offsets[std::min(5, at + 1)] + code];
        }
        return total;
    }
};

struct Move {
    int first, second;

    int delta(Key const& key) const {
        return (first < 26 ? key[second] : second) - key[first];
    }

    void commit(Key& key) const {
        if (first < 26) std::swap(key[first], key[second]);
        else key[first] = second;
    }
};

struct alignas(64) Block {
    std::array<int, 48> words{};
};

struct State {
    Block ids;
    Block scores;
    int total{};
};

struct Search {
    Partition const& partition;
    Table const& table;
    std::array<Block, 32> influence{};
    std::vector<Move> moves;

    Search(Partition const& source, Table const& objective) : partition(source), table(objective) {
        for (int end = 0; end < width; ++end) {
            int pos = end < 13 ? end : end - 13;
            for (int d = 0; d <= std::min(4, pos); ++d)
                influence[source.labels[end - d]].words[end] += factors::power[d];
        }
        for (int i = 0; i < partition.known; ++i)
            for (int j = i + 1; j < 26; ++j) moves.push_back({i, j});
        for (int i = 0; i < partition.extra; ++i)
            for (int j = 0; j < 26; ++j) moves.push_back({26 + i, j});
        if (moves.empty()) throw std::invalid_argument("Empty move set");
    }

    State initialize(Key const& key) const {
        State state{};
        for (int i = 0; i < width; ++i) {
            int pos = i < 13 ? i : i - 13;
            int code = table.offsets[std::min(5, pos + 1)];
            for (int k = 0; k < absent; ++k) code += key[k] * influence[k].words[i];
            state.ids.words[i] = code;
            state.scores.words[i] = table.weights.at(code);
            state.total += state.scores.words[i];
        }
        return state;
    }

    void update_scalar(State const& current, Move change, int delta, State& trial) const {
        auto const& a = influence[change.first].words;
        auto const& b = influence[change.first < 26 ? change.second : absent].words;
        int score = 0;
        for (int i = 0; i < width; ++i) {
            int id = current.ids.words[i] + delta * (a[i] - b[i]);
            trial.ids.words[i] = id;
            trial.scores.words[i] = a[i] == b[i] ? current.scores.words[i] : table.weights[id];
            score += trial.scores.words[i];
        }
        trial.total = score;
    }

    void update(State const& current, Move change, int delta, State& trial) const {
#if defined(__AVX512F__)
        auto const& a = influence[change.first].words;
        auto const& b = influence[change.first < 26 ? change.second : absent].words;
        auto multiplier = _mm512_set1_epi32(delta);
        auto total = _mm512_setzero_si512();
        for (int pos = 0; pos < 48; pos += 16) {
            auto d = _mm512_sub_epi32(_mm512_load_si512(a.data() + pos), _mm512_load_si512(b.data() + pos));
            auto mask = _mm512_cmpneq_epi32_mask(d, _mm512_setzero_si512());
            auto next = _mm512_add_epi32(_mm512_load_si512(current.ids.words.data() + pos),
                                         _mm512_mullo_epi32(d, multiplier));
            auto weights = _mm512_mask_i32gather_epi32(_mm512_load_si512(current.scores.words.data() + pos),
                                                       mask, next, table.weights.data(), sizeof(int));
            _mm512_store_si512(trial.ids.words.data() + pos, next);
            _mm512_store_si512(trial.scores.words.data() + pos, weights);
            total = _mm512_add_epi32(total, weights);
        }
        trial.total = _mm512_reduce_add_epi32(total);
#else
        update_scalar(current, change, delta, trial);
#endif
    }
};

struct Landscape {
    int higher{}, ties{}, gain{};
    int swap_higher{}, free_higher{};
};

inline Landscape neighbors(Search const& search, Key const& key) {
    Landscape result;
    auto start = search.initialize(key);
    State trial;
    for (auto change : search.moves) {
        auto delta = change.delta(key);
        if (!delta) continue;
        search.update(start, change, delta, trial);
        int improvement = trial.total - start.total;
        result.ties += improvement == 0;
        result.higher += improvement > 0;
        result.gain = std::max(result.gain, improvement);
        if (improvement > 0) ++(change.first < 26 ? result.swap_higher : result.free_higher);
    }
    return result;
}

inline Key random_key(std::mt19937_64& rng) {
    Key key{};
    std::iota(key.begin(), key.begin() + 26, 0);
    for (int i = 25; i > 0; --i) std::swap(key[i], key[rng() % (i + 1)]);
    for (int i = 26; i < absent; ++i) key[i] = rng() % 26;
    return key;
}

struct Best {
    int score = factors::impossible;
    Key assignment{};
    void consider(int value, Key const& other) {
        if (value > score) {
            score = value;
            assignment = other;
        }
    }
};

struct Schedule {
    int restarts;
    std::vector<double> inverse;

    Schedule(int repeat, int steps) : restarts(repeat) {
        if (repeat < 1 || steps < 1) throw std::invalid_argument("Empty schedule");
        inverse.reserve(steps);
        for (int i = 0; i < steps; ++i) {
            auto temperature = 4.5 * std::pow(0.12 / 4.5, double(i) / steps);
            inverse.push_back(1.0 / (temperature * language::Logs::scale));
        }
    }
};

inline Best improve(Search const& s, Best best) {
    for (;;) {
        auto key = best.assignment;
        auto state = s.initialize(key);
        State trial;
        for (auto move : s.moves) {
            auto delta = move.delta(key);
            if (!delta) continue;
            s.update(state, move, delta, trial);
            if (trial.total > best.score) {
                auto candidate = key;
                move.commit(candidate);
                best.consider(trial.total, candidate);
            }
        }
        if (best.score == state.total) return best;
    }
}

inline Best anneal(Search const& search, Schedule const& schedule, uint64_t seed) {
    std::mt19937_64 rng(seed);
    Best best;
    for (int rep = 0; rep < schedule.restarts; ++rep) {
        auto key = random_key(rng);
        auto current = search.initialize(key);
        State trial;
        Best local{current.total, key};
        for (auto beta : schedule.inverse) {
            auto move = search.moves[rng() % search.moves.size()];
            int delta = move.delta(key);
            if (!delta) continue;
            search.update(current, move, delta, trial);
            int difference = trial.total - current.total;
            if (difference < 0 && (rng() >> 11) * 0x1.0p-53 >= std::exp(beta * difference)) continue;
            move.commit(key);
            current = trial;
            local.consider(current.total, key);
        }
        local = improve(search, local);
        best.consider(local.score, local.assignment);
    }
    if (best.score != search.table.score(search.partition.text(best.assignment)))
        throw std::logic_error("Incremental scoring failed");
    return best;
}
}
