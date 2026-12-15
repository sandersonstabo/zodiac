#pragma once
#include "local.hpp"
#include <map>
#include <utility>

namespace infill {
struct Candidate {
    Cost loss;
    std::string word;
    auto operator<=>(Candidate const&) const = default;
};

struct Best {
    std::vector<Candidate> entries;

    Cost limit() const {
        return entries.size() == 2 ? entries[1].loss : infinity;
    }

    void offer(Cost loss, std::string const& word) {
        if (loss > limit()) return;
        for (auto const& entry : entries) if (entry.word == word) return;
        if (entries.size() < 2) entries.push_back({loss,word});
        else if (loss < limit() || word < entries[1].word) entries[1] = {loss,word};
        else return;
        if (entries.size() == 2 && entries[1] < entries[0]) std::swap(entries[0],entries[1]);
    }

    void join(Best const& other) {
        for (auto const& e : other.entries) offer(e.loss,e.word);
    }
};

using Classes = std::array<Best,2>;

inline Classes product(Classes const& left, Classes const& right) {
    Classes result;
    for (unsigned a : {0u,1u}) for (unsigned b : {0u,1u}) {
        for (auto const& x : left[a].entries) for (auto const& y : right[b].entries) {
            std::string word = x.word;
            for (unsigned j = 0; j < word.size(); ++j)
                if (y.word[j] != '.') word[j] = y.word[j];
            result[a|b].offer(x.loss+y.loss,word);
        }
    }
    return result;
}

struct Order {
    Cost cut;
    unsigned below = 0;
    std::vector<Cost> gaps;
    bool full() const { return below >= 32; }
    void offer(Cost loss) {
        if (loss < cut) ++below;
        if (loss < cut || gaps.size() < 33) gaps.push_back(loss);
    }
};

struct Solver {
    Forecast& model;
    std::string word;
    Group group;
    Range domain;
    bool flags;
    std::vector<unsigned> possible;
    Classes result;
    std::uint64_t states = 0;

    Solver(Forecast& f, std::string const& visible, Group const& part, Range const& letters, bool required)
        : model(f), word(visible), group(part), domain(letters), flags(required), possible(part.size()+1,1) {
        for (int i = static_cast<int>(part.size())-1; i >= 0; --i) {
            unsigned allow = domain[i];
            possible[i] = (allow & ~needed ? possible[i+1] : 0) | (allow & needed ? 2 : 0);
        }
    }

    Cost bound(unsigned depth, bool found) const {
        if (!flags) return result[0].limit();
        if (found || possible[depth] == 2) return result[1].limit();
        if (possible[depth] == 1) return result[0].limit();
        return std::max(result[0].limit(),result[1].limit());
    }

    void optimize(unsigned depth, Cost current, bool found) {
        ++states;
        auto f = group[depth];
        auto choices = model.predict(word,f);
        for (Cost option : choices) {
            Cost next = current + (option >> 5);
            if (next > bound(depth,found)) break;
            Mask bit = 1u << (option & 31);
            if (!(bit & domain[depth])) continue;
            bool hit = found || (flags && (bit & needed));
            if (next > bound(depth+1,hit)) continue;
            word[f.center] = static_cast<char>('A'+(option & 31));
            if (depth+1 == group.size()) result[hit].offer(next,word);
            else optimize(depth+1,next,hit);
        }
    }

    void count(unsigned depth, Cost current, Order& rank) {
        ++states;
        auto f = group[depth];
        auto choices = model.predict(word,f);
        for (Cost option : choices) {
            Cost next = current + (option >> 5);
            if (next > rank.cut || rank.full()) break;
            word[f.center] = static_cast<char>('A'+(option & 31));
            if (depth+1 == group.size()) rank.offer(next);
            else count(depth+1,next,rank);
        }
    }
};

inline Order combine(Order const& previous, Order const& tail, Cost offset) {
    Order result{previous.cut,0,{}};
    for (Cost x : previous.gaps) for (Cost y : tail.gaps) {
        Cost gap = x + (y-offset);
        if (gap <= previous.cut) result.offer(gap);
        if (result.full()) return result;
    }
    return result;
}

struct Answer {
    Best best;
    Cost truth = 0;
    unsigned below = 0, equal = 0, largest = 0, groups = 0;
    std::uint64_t states = 0;
};

inline Range project(Range const& row, Group const& group) {
    Range domain;
    for (auto f : group) domain.push_back(row[f.center]);
    return domain;
}

inline Answer solve(Forecast& model, Task const& task) {
    Answer answer;
    auto groups = split(task);
    answer.groups = groups.size();
    std::vector<std::map<Range,Classes>> cache(groups.size());
    for (auto const& row : task.rows) {
        Classes frontier;
        frontier[0].offer(0,task.visible);
        for (unsigned i = 0; i < groups.size(); ++i) {
            auto const& group = groups[i];
            answer.largest = std::max(answer.largest,static_cast<unsigned>(group.size()));
            auto domain = project(row,group);
            auto [where,fresh] = cache[i].try_emplace(domain);
            if (fresh) {
                Solver search(model,task.visible,group,domain,task.require);
                search.optimize(0,0,false);
                answer.states += search.states;
                where->second = std::move(search.result);
            }
            frontier = product(frontier,where->second);
        }
        answer.best.join(frontier[task.require]);
    }
    if (answer.best.entries.empty()) throw std::logic_error("Unsatisfiable query");
    if (task.truth == "-") return answer;
    for (auto const& group : groups) answer.truth += model.cost(task.truth,group);
    if (answer.truth < answer.best.entries[0].loss) throw std::logic_error("Inconsistent minimum");
    Order rank{answer.truth-answer.best.entries[0].loss,0,{0}};
    for (unsigned i = 0; i < groups.size(); ++i) {
        auto const& group = groups[i];
        auto const& [domain,values] = *cache[i].begin();
        Cost offset = values[0].entries.front().loss;
        Order part{rank.cut+offset,0,{}};
        Solver search(model,task.visible,group,domain,false);
        search.count(0,0,part);
        answer.states += search.states;
        if (part.full()) {
            answer.below = 32;
            return answer;
        }
        rank = combine(rank,part,offset);
        if (rank.full()) {
            answer.below = 32;
            return answer;
        }
    }
    answer.below = rank.below;
    answer.equal = std::min(33u-answer.below,static_cast<unsigned>(rank.gaps.size())-rank.below);
    return answer;
}
}
