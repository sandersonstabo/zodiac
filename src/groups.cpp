#include "groups.hpp"

#include <charconv>
#include <iostream>

namespace {
struct Case {
    std::string key, control;
    int id;
    groups::Partition partition;
    std::string answer;
};

std::vector<Case> trials_for_keys(int controls) {
    std::vector<Case> cases;
    auto input = reuse::Messages::printed();
    for (std::string source : {"z340", "z408"}) {
        auto key = input.known(Solution(source));
        if (controls) {
            cases.push_back({source, "observed", 0, {input, key}, {}});
            for (int i = 1; i <= controls; ++i) {
                for (bool narrowed : {false, true}) {
                    std::mt19937_64 rng(530413ULL + 1900041ULL * narrowed + i);
                    auto altered = reuse::permute(input, key, narrowed, rng);
                    cases.push_back({source, narrowed ? "restricted" : "shuffle", i, {input, altered}, {}});
                }
            }
        } else {
            for (std::string code : {"z340", "z408"}) {
                int i = 0;
                for (auto const& t : planted::trials_for(read_solution(code))) {
                    auto plain = t.short_part.literal + t.long_part.literal;
                    cases.push_back({source, code, ++i, groups::plant(t, key), plain});
                }
            }
        }
    }
    return cases;
}

int number(std::string_view text) {
    int v;
    auto r = std::from_chars(text.data(), text.data() + text.size(), v);
    if (r.ec != std::errc{} || r.ptr != text.data() + text.size() || v < 0 || v > 1000000)
        throw std::invalid_argument("Bad integer");
    return v;
}
}

int main(int argc, char** argv) {
    if (argc < 5 || argc > 6) return 1;
    language::Sources docs(argv[1]);
    auto cases = trials_for_keys(number(argv[2]));
    groups::Schedule schedule(number(argv[3]), number(argv[4]));
    if (argc == 6) {
        if (std::string_view(argv[5]) != "--books") return 1;
        docs.train = language::general(argv[1]);
    }
    groups::Table table(language::Logs(language::Model(docs.train), language::Model(docs.letters)));
    docs.train.clear();
    std::vector<groups::Best> results(cases.size());
    #pragma omp parallel for schedule(dynamic, 1)
    for (size_t i = 0; i < cases.size(); ++i) {
        groups::Search search(cases[i].partition, table);
        results[i] = groups::anneal(search, schedule, 3903437ULL + cases[i].id * 787ULL);
    }
    std::cout << "base\tgroup\tid\tknown\tfree\tscore\ttruth\tshort_right\tlong_right\tbetter_swaps\tbetter_free\tties\tbest_gain\tleft\tright\n";
    for (size_t i = 0; i < cases.size(); ++i) {
        auto const& item = cases[i];
        auto guess = item.partition.text(results[i].assignment);
        int a = 0, b = 0;
        for (size_t k = 0; k < item.answer.size(); ++k)
            (k < 13 ? a : b) += guess[k] == item.answer[k];
        std::cout << item.key << '\t' << item.control << '\t' << item.id << '\t' << item.partition.known << '\t'
                  << item.partition.extra << '\t' << results[i].score << '\t'
                  << (item.answer.empty() ? 0 : table.score(item.answer)) << '\t' << a << '\t' << b << '\t';
        groups::Landscape local{};
        if (!item.answer.empty()) {
            auto recovered = groups::recover(item.partition, item.answer);
            local = groups::neighbors(groups::Search(item.partition, table), recovered);
        }
        std::cout << local.swap_higher << '\t' << local.free_higher << '\t' << local.ties << '\t' << local.gain << '\t';
        if (item.control == "observed") std::cout << guess.substr(0, 13) << '\t' << guess.substr(13);
        else std::cout << "-\t-";
        std::cout << '\n';
    }
}
