#include "spelling.hpp"
#include "../language.hpp"
#include "../passages.hpp"

#include <iostream>
#include <sstream>
#include <tuple>

namespace {
using namespace runs;
using Path = std::filesystem::path;

std::vector<Form> forms(Path const& source) {
    std::ifstream input(source);
    std::map<std::pair<Test, Text>, Form> forms;
    Text line;
    if (!std::getline(input, line) || !line.starts_with("case\tx\ty\tlength\t"))
        throw std::invalid_argument("Incompatible class table");
    while (std::getline(input, line)) {
        std::istringstream fields(line);
        std::array<Text, 10> f;
        for (auto& item : f) if (!std::getline(fields, item, '\t')) throw std::invalid_argument("Class data");
        int n = std::stoi(f[3]) - 3;
        int p = int(std::find(labels.begin(), labels.end(), f[5]) - labels.begin());
        auto const& word = f[4];
        if (n < 0 || n > 2 || p > 2 || word.size() != 13 ||
            classes(word) != std::set<char>(word.begin(), word.end()).size())
            throw std::invalid_argument("Class definition");
        auto key = std::pair{Test(n), word};
        forms.try_emplace(key, Form{word, Test(n), {}}).first->second.add(Profile(p), f[6]);
    }
    if (!input.eof() || forms.empty()) throw std::invalid_argument("Class table");
    std::vector<Form> list;
    for (auto& [_, f] : forms) list.push_back(std::move(f));
    return list;
}

std::array<Alphabet, 3> counts(Path const& source) {
    std::array<Alphabet, 3> result{};
    result[0].fill(1);
    for (size_t p = 1; p < labels.size(); ++p) {
        std::ifstream input(source / (Text(labels[p]) + "-key.tsv"));
        Text line;
        std::set<char> seen;
        while (std::getline(input, line)) {
            if (line.size() != 3 || line[1] != '\t' || !seen.insert(line[0]).second)
                throw std::invalid_argument("Key table");
            ++result[p][symbol(line[2])];
        }
        if (!input.eof() || seen.empty()) throw std::invalid_argument("Missing key");
    }
    return result;
}

using Scope = std::pair<Text, bool>;
using Key = std::tuple<size_t, Test, Profile, Size>;
struct Entry {
    uint64_t count{};
    Text document, observed, proposed;
    size_t position{};

    void add(View name, size_t start, View source, View target, uint64_t copies = 1) {
        if (!count) {
            document = name;
            observed = source;
            proposed = target;
            position = start;
        }
        count += copies;
    }
};

struct Score {
    std::array<uint64_t, 16> trials{};
    std::map<Key, Entry> results;

    void merge(Score const& score) {
        for (size_t j = 0; j < trials.size(); ++j) trials[j] += score.trials[j];
        for (auto const& [key, v] : score.results)
            results[key].add(v.document, v.position, v.observed, v.proposed, v.count);
    }
};

using Scores = std::map<Scope, Score>;

void count(Scores& out, Lookup const& lookup, Text const& category, View name, View text,
           passages::Text const* spaced = nullptr) {
    Score& all = out[{category, false}];
    Score* whole = spaced ? &out[{category, true}] : nullptr;
    stream(text, 11, 15, [&](size_t start, size_t n, uint64_t word) {
        ++all.trials[n];
        bool full = spaced && spaced->whole(start, n);
        if (full) ++whole->trials[n];
        if (!lookup.possible(word)) return;
        auto slice = text.substr(start, n);
        lookup.find(word, slice, [&](Test t, Profile p, Hit const& hit) {
            Key key(n, t, p, hit.distance);
            all.results[key].add(name, start + 1, slice, hit.example);
            if (full) whole->results[key].add(name, start + 1, slice, hit.example);
        });
    });
}

void scan(Scores& out, Lookup const& lookup, Text const& category, language::Documents const& documents) {
    std::vector<Scores> parts(documents.size());
    #pragma omp parallel for schedule(dynamic)
    for (long k = 0; k < long(documents.size()); ++k)
        count(parts[k], lookup, category, std::to_string(k + 1), documents[k]);
    for (auto& part : parts)
        for (auto& [group, result] : part) out[group].merge(result);
}

Text kind(Text const& name) {
    if (name == "z408" || name == "z340" || name == "game" || name == "essay" || name == "mikado" ||
        name == "goldbug") return name;
    if (name.starts_with("savoy")) return "plays";
    if (name.starts_with("poe")) return "stories";
    if (name.starts_with("1969")) return "earlier";
    if (name.starts_with("197")) return "later";
    throw std::invalid_argument("Unrecognized work " + name);
}

void report(Scores const& data) {
    std::cout << "group\twhole\tlength\ttrials\toverlap\tprofile\tedits\thits\tdocument\tstart\tobserved\treading\n";
    for (auto const& [group, score] : data) {
        for (size_t n = 11; n <= 15; ++n) {
            for (Test t : {Test::Three, Test::Four, Test::Five}) {
                for (Profile p : {Profile::Free, Profile::Early, Profile::Late}) {
                    for (Size d = Size(n < 13 ? 13 - n : n - 13); d <= (t == Test::Three ? 1 : 2); ++d) {
                        auto it = score.results.find(Key(n, t, p, d));
                        Entry e = it == score.results.end() ? Entry{} : it->second;
                        std::cout << group.first << '\t' << group.second << '\t' << n << '\t' << score.trials[n]
                                  << '\t' << names[size_t(t)] << '\t' << labels[size_t(p)] << '\t' << int(d)
                                  << '\t' << e.count << '\t' << (e.count ? e.document : "-") << '\t' << e.position
                                  << '\t' << (e.count ? e.observed : "-") << '\t' << (e.count ? e.proposed : "-") << '\n';
                    }
                }
            }
        }
    }
}

}

int main(int argc, char** argv) {
    if (argc != 5) throw std::invalid_argument("Expected classes, key directory, inputs directory and corpus");
    Path inputs(argv[3]);
    View corpus(argv[4]);
    Lookup lookup(forms(argv[1]), counts(argv[2]));
    Scores data;
    if (corpus == "passages" || corpus == "all") {
        for (auto const& work : passages::load((inputs / "texts.tsv").string())) {
            if ((work.name == "z408" && work.letters.size() != 390) ||
                (work.name == "z340" && work.letters.size() != 340))
                throw std::invalid_argument("Unexpected solved length");
            count(data, lookup, kind(work.name), work.name, work.letters, &work);
        }
    }
    if (corpus == "all") {
        language::Sources sources(inputs);
        scan(data, lookup, "brown-train", sources.train);
        scan(data, lookup, "brown-held", sources.held);
        scan(data, lookup, "books", language::general(inputs));
    }
    if (data.empty()) throw std::invalid_argument("Expected passages or all");
    report(data);
}
