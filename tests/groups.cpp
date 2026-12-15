#include "../src/groups.hpp"

#include <cassert>

int main() {
    auto pair = reuse::Messages::printed();
    std::mt19937_64 rng(86220);
    language::Model generic({"HELLOTHERE", "YESTERDAY", "FREQUENTLY", "FREQUENCIES", "TODAY"});
    language::Model early({"WHY", "THERE", "ALREADY"});
    language::Logs logs(generic, early);
    groups::Table table(logs);
    for (std::string source : {"z340", "z408"}) {
        auto key = pair.known(Solution(source));
        auto permuted = key;
        for (auto& c : permuted)
            if (c) c = 'A' + ((c - 'A') * 7 + 11) % 26;
        auto assigned = groups::Partition(pair, key);
        assert(assigned.labels == groups::Partition(pair, permuted).labels);
        for (int round = 0; round < 7; ++round) {
            auto shuffled = reuse::permute(pair, key, round % 2, rng);
            groups::Partition form(pair, shuffled);
            groups::Search search(form, table);
            auto proposal = groups::random_key(rng);
            auto state = search.initialize(proposal);
            for (int n = 0; n < 650; ++n) {
                auto change = search.moves[rng() % search.moves.size()];
                auto delta = change.delta(proposal);
                groups::State trial, scalar;
                search.update(state, change, delta, trial);
                search.update_scalar(state, change, delta, scalar);
                change.commit(proposal);
                auto ref = search.initialize(proposal);
                assert(trial.ids.words == ref.ids.words && trial.ids.words == scalar.ids.words);
                assert(trial.scores.words == ref.scores.words && trial.scores.words == scalar.scores.words);
                auto text = form.text(proposal);
                int full = logs.score(text.substr(0, 13)) + logs.score(text.substr(13));
                assert(full == ref.total && full == trial.total && full == scalar.total);
                state = trial;
            }
            auto recovered = groups::recover(form, form.text(proposal));
            assert(form.text(recovered) == form.text(proposal));
            int better = 0, ties = 0, gain = 0;
            for (auto move : search.moves) {
                auto alternative = recovered;
                move.commit(alternative);
                auto text = form.text(alternative);
                if (text == form.text(proposal)) continue;
                int value = table.score(text) - state.total;
                better += value > 0;
                ties += value == 0;
                gain = std::max(gain, value);
            }
            auto local = groups::neighbors(search, recovered);
            assert(local.higher == better && local.ties == ties && local.gain == gain);
            assert(local.higher == local.swap_higher + local.free_higher);
            auto peak = groups::anneal(search, {2, 150}, 8410 + round);
            auto after = groups::improve(search, peak);
            assert(peak.score == after.score && peak.score == table.score(form.text(peak.assignment)));
        }
    }
}
