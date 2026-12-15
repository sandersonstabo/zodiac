#pragma once

#include "space.hpp"
#include <filesystem>
#include <limits>
#include <queue>

namespace exhaustive {
constexpr auto offsets() {
    std::array<unsigned,7> values{};
    unsigned span = 1;
    for (int i = 1; i <= 5; ++i) {
        span *= 27;
        values[i+1] = values[i] + span;
    }
    return values;
}

constexpr auto first = offsets();
using Contexts = std::array<unsigned, width>;

inline Contexts contexts(Sequence const& word, std::string_view prefix = {}) {
    if (prefix.size() > 4 || !std::ranges::all_of(prefix,uppercase))
        throw std::invalid_argument("Invalid transition prefix");
    Contexts result{};
    for (int i = 0; i < width; ++i) {
        unsigned address = 0;
        int extra = static_cast<int>(prefix.size());
        for (int j = std::max(-extra,i-4); j < 0; ++j) address = 27 * address + (prefix[j+extra]-'A');
        for (int j = std::max(0,i-4); j <= i; ++j) address = 27 * address + word[j];
        result[i] = first[std::min(i+extra+1,5)] + address;
    }
    return result;
}

class Costs {
    std::vector<uint32_t> data;

public:
    explicit Costs(std::filesystem::path const& file) : data(first[6]) {
        std::ifstream in(file,std::ios::binary);
        if (!in.read(reinterpret_cast<char*>(data.data()),data.size()*sizeof(data[0])) ||
            in.peek() != std::char_traits<char>::eof() || std::ranges::max(data) > 1000000)
            throw std::invalid_argument("Corrupt loss table");
        for (unsigned n = 1; n <= 5; ++n) {
            unsigned factor = 1;
            for (unsigned i = 0; i < n; ++i, factor *= 27) {
                for (unsigned start = first[n]; start < first[n+1]; start += 27 * factor) {
                    for (unsigned offset = 0; offset < factor; ++offset) {
                        uint32_t best = data[start+offset];
                        for (unsigned j = 1; j < 26; ++j)
                            best = std::min(best,data[start+offset+j*factor]);
                        if (best != data[start+offset+26*factor])
                            throw std::invalid_argument("Nonminimal context bound");
                    }
                }
            }
        }
    }

    uint32_t operator[](unsigned id) const { return data[id]; }

    uint32_t score(std::string_view text, std::string_view prefix = {}) const {
        if (text.size() != width || !std::ranges::all_of(text,uppercase))
            throw std::invalid_argument("Expected a complete reading");
        Sequence word;
        for (int i = 0; i < width; ++i) word[i] = text[i]-'A';
        uint32_t sum = 0;
        for (unsigned id : contexts(word,prefix)) sum += data[id];
        return sum;
    }
};

using Candidate = std::pair<uint32_t,std::string>;

struct Top {
    size_t capacity;
    std::priority_queue<Candidate> values;

    explicit Top(size_t keep) : capacity(keep) {
        if (!keep) throw std::invalid_argument("Cannot keep zero entries");
    }

    uint32_t limit() const {
        return values.size() < capacity ? std::numeric_limits<uint32_t>::max() : values.top().first;
    }

    void visit(uint32_t score, Sequence const& word) {
        Candidate entry{score,encode(word)};
        if (values.size() == capacity) {
            if (entry >= values.top()) return;
            values.pop();
        }
        values.push(std::move(entry));
    }

    std::vector<Candidate> ordered() const {
        auto copy = values;
        std::vector<Candidate> result;
        while (!copy.empty()) {
            result.push_back(copy.top());
            copy.pop();
        }
        std::ranges::reverse(result);
        return result;
    }
};

struct Rank {
    uint32_t reference;
    uint64_t better{}, equal{};

    uint32_t limit() const { return reference; }
    void visit(uint32_t score, Sequence const&) {
        better += score < reference;
        equal += score == reference;
    }
};

struct Change {
    unsigned index;
    unsigned factor;
};

struct Layer {
    Bits sites, letters, possible;
    std::array<Change,width> affected;
    unsigned count{};

    void prepare(Group const& group, Bits suffix) {
        sites = group.sites;
        letters = group.letters;
        possible = suffix;
        count = 0;
        for (int i = 0; i < width; ++i) {
            unsigned delta = 0;
            for (int j = std::max(0,i-4); j <= i; ++j)
                delta = delta * 27 + ((sites >> j) & 1);
            if (delta) affected[count++] = Change{static_cast<unsigned>(i),delta};
        }
    }
};

struct Node {
    Contexts address;
    std::array<uint32_t,width> cost;
    uint32_t value;
};

struct Work {
    uint64_t tried{}, bounded{}, finished{};
};

template<class Weights, class Collector>
class Search {
    Weights const& costs;
    Collector& output;
    Sequence word;
    Work work;
    std::array<Layer,max_groups> levels;
    unsigned depth;

    void branch(unsigned d, Bits free, Bits needed, Node const& node) {
        if (d == depth) {
            if (needed) return;
            ++work.finished;
            output.visit(node.value,word);
            return;
        }
        auto const& layer = levels[d];
        Bits choices = free & layer.letters;
        if (Bits forced = needed & ~layer.possible) {
            if (!std::has_single_bit(forced)) return;
            choices &= forced;
        } else if (static_cast<unsigned>(std::popcount(needed)) == depth - d) {
            choices &= needed;
        }
        for (; choices; choices &= choices - 1) {
            ++work.tried;
            unsigned c = std::countr_zero(choices);
            uint32_t limit = output.limit();
            Node child = node;
            for (unsigned k = 0; k < layer.count; ++k) {
                auto [index,factor] = layer.affected[k];
                auto addr = child.address[index] -= (26u-c) * factor;
                auto value = costs[addr];
                child.value = child.value - node.cost[index] + value;
                child.cost[index] = value;
                if (child.value > limit) break;
            }
            if (child.value > limit) {
                ++work.bounded;
                continue;
            }
            for (Bits sites = layer.sites; sites; sites &= sites - 1)
                word[std::countr_zero(sites)] = static_cast<unsigned char>(c);
            auto bit = 1u << c;
            branch(d+1, free ^ bit, needed & ~bit, child);
        }
    }

public:
    Search(Weights const& model, Collector& collector) : costs(model), output(collector) {}

    Work run(Space const& space, std::string_view prefix = {}) {
        work = {};
        word = space.base;
        Node root{};
        root.address = contexts(word,prefix);
        for (int i = 0; i < width; ++i) {
            root.cost[i] = costs[root.address[i]];
            root.value += root.cost[i];
        }
        for (auto const& plan : space.plans) {
            depth = static_cast<unsigned>(plan.groups.size());
            Bits suffix = 0;
            for (unsigned i = depth; i--;) {
                levels[i].prepare(plan.groups[i],suffix);
                suffix |= plan.groups[i].letters;
            }
            if (root.value <= output.limit()) branch(0,alphabet,plan.required,root);
        }
        return work;
    }
};
}
