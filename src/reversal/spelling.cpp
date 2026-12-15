#include "edits.hpp"
#include "workers.hpp"
#include <iostream>

namespace reversal {
using Stage = UnitCheck::Stage;

struct Source {
    unsigned document, offset;
    std::string phrase;
};

struct Point {
    Repair repair;
    Position flips;
    uint32_t occurrence;
};

struct Batch {
    std::array<std::vector<Point>,trials> hits;
    std::map<unsigned,Source> sample;
    uint32_t windows = 0;
    uint64_t variants = 0;

    void record(Edit edit, Index const& search, Phrase const& phrase, unsigned doc, unsigned start) {
        auto window = ++windows;
        variants += 1u << phrase.movable.size();
        auto bound = feasibility(phrase.text);
        if (bound == Feasibility::too_far || (edit == Edit::remove && bound != Feasibility::exact)) return;
        phrase.orientations([&](std::string const& word, unsigned turns) {
            search.each(word,[&](unsigned id, Repair const& entry) {
                hits[id].push_back({entry,Position(turns),window});
                if (id == 0 && !sample.contains(window))
                    sample.emplace(window,Source{doc,start,phrase.spaced()});
            });
        });
    }
};

struct Row {
    std::array<std::array<Count,4>,2> score{};

    void combine(std::array<std::array<Once,4>,2> const& rows) {
        for (unsigned i = 0; i < 2; ++i) for (unsigned j = 0; j < 4; ++j) score[i][j] += rows[i][j].saved;
    }
};

struct Actual {
    std::ofstream evidence;
    std::array<std::array<std::set<std::string>,4>,2> sources,texts;

    explicit Actual(std::string const& root) : evidence(root+"-matches.tsv") {
        if (!evidence) throw std::invalid_argument("Cannot open matches table");
        evidence << "document\tstart\tsource\tturns\treading\tfrom\tto\tempirical\tordinary\n";
    }

    void add(Source const& src, std::string const& word, unsigned flips, Stage grade,
             char from, char to, bool recognized) {
        for (unsigned i = 0; i <= unsigned(recognized); ++i) for (unsigned j = 0; j <= unsigned(grade); ++j) {
            sources[i][j].insert(src.phrase);
            texts[i][j].insert(word);
        }
        if (grade >= Stage::reversed)
            evidence << src.document+1 << '\t' << src.offset+1 << '\t' << src.phrase << '\t' << flips
                     << '\t' << word << '\t' << from << '\t' << to << '\t' << recognized << '\t'
                     << (grade == Stage::ordinary) << '\n';
    }
};

void accumulate(Row& out, UnitCheck& verify, Edit edit, AlphabetChanges const& changes, Batch const& batch,
                unsigned id, Actual* result) {
    std::array<std::array<Once,4>,2> totals{};
    for (auto const& item : batch.hits[id]) {
        item.repair.expand(edit,[&](std::string const& letters, char a, char b) {
            bool seen = changes.accepts(a,b);
            auto grade = verify.evaluate(letters);
            for (unsigned i = 0; i <= unsigned(seen); ++i) for (unsigned j = 0; j <= unsigned(grade); ++j)
                totals[i][j].record(item.occurrence,item.flips);
            if (result) result->add(batch.sample.at(item.occurrence),letters,item.flips,grade,a,b,seen);
        });
    }
    out.combine(totals);
}

void save(std::string const& base, std::string const& pool, Edit edit, Orders const& orders, Actual& real,
          std::vector<Row> const& records, uint64_t n, uint64_t turns) {
    std::ofstream summary(base+"-orders.tsv");
    if (!summary) throw std::invalid_argument("Cannot write order table");
    summary << "index\tsigns";
    std::vector<std::string> stages{"plain","cycle","either","ordinary"};
    for (auto name : {"all","empirical"}) for (auto& grade : stages)
        for (auto scope : {"direct","one","any"}) summary << '\t' << name << '_' << grade << '_' << scope;
    summary << '\n';
    for (unsigned i = 0; i < trials; ++i) {
        summary << i << '\t' << orders.sample[i].signs;
        for (auto const& subset : records[i].score) for (auto const& c : subset)
            summary << '\t' << c.direct << '\t' << c.one << '\t' << c.any;
        summary << '\n';
    }
    if (!summary.flush() || !real.evidence.flush()) throw std::runtime_error("Incomplete output");
    for (unsigned i = 0; i < 2; ++i) for (unsigned j = 0; j < 4; ++j) {
        auto item = records.front().score[i][j];
        unsigned direct = 0, one = 0, any = 0;
        for (auto const& r : records) {
            auto cmp = r.score[i][j];
            direct += cmp.direct >= item.direct;
            one += cmp.one >= item.one;
            any += cmp.any >= item.any;
        }
        std::cout << pool << '\t' << width(edit) << '\t' << n << '\t' << turns << '\t'
                  << (i ? "empirical" : "all") << '\t' << stages[j] << '\t' << item.direct << '\t'
                  << item.one << '\t' << item.any << '\t' << direct << '\t' << one << '\t' << any
                  << '\t' << real.sources[i][j].size() << '\t' << real.texts[i][j].size() << '\n';
    }
    std::cout.flush();
}

void process(std::string const& folder, std::string const& results, Edit edit, std::string const& pool) {
    auto input = documents(folder,pool);
    Orders orders(read_pattern("z13").symbols);
    auto z32 = read_pattern("z32").symbols;
    auto changes = observed();
    Index search(orders,edit);
    auto base = results+"/"+pool+"-"+std::to_string(width(edit));
    std::vector<Row> records(trials);
    std::vector<UnitCheck> models;
    for (auto const& s : orders.sample) models.emplace_back(s.signs,z32);
    Actual real(base);
    uint64_t windows = 0, turns = 0;
    unsigned end = 0;
    while (end < input.size()) {
        unsigned start = end;
        size_t volume = 0;
        while (end < input.size() && volume < 70000000) volume += input[end++].size();
        std::vector<Batch> batch(workers());
#pragma omp parallel for schedule(static)
        for (unsigned d = start; d < end; ++d) {
            auto& local = batch[current()];
            phrases(input[d],[&](auto const& phrase, unsigned pos) {
                local.record(edit,search,phrase,d,pos);
            },width(edit));
        }
        for (auto const& part : batch) {
            windows += part.windows;
            turns += part.variants;
        }
#pragma omp parallel for schedule(dynamic)
        for (unsigned i = 0; i < trials; ++i)
            for (auto const& part : batch)
                accumulate(records[i],models[i],edit,changes,part,i,i == 0 ? &real : nullptr);
    }
    save(base,pool,edit,orders,real,records,windows,turns);
}
}

int main(int argc, char** argv) {
    if (argc < 5) return 1;
    std::string mode = argv[3];
    using namespace reversal;
    std::cout << "sample\tlength\twindows\tvariants\tedits\tstage\tdirect\tone\tany\trank_direct"
                 "\trank_one\trank_any\tsources\treadings\n";
    if (mode != "12" && mode != "13" && mode != "14" && mode != "all") return 1;
    for (auto kind : {Edit::replace,Edit::insert,Edit::remove})
        if (mode == "all" || mode == std::to_string(width(kind)))
            for (int i = 4; i < argc; ++i) process(argv[1],argv[2],kind,argv[i]);
    return std::cout ? 0 : 2;
}
