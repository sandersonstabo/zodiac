#include "inverse.hpp"
#include "sources.hpp"
#include "../language.hpp"
#include "../passages.hpp"

#include <fstream>
#include <iostream>
#include <tuple>

namespace {
using namespace runs;
using namespace runs::inverse;
using Path=std::filesystem::path;

struct Found {
    Text doc;
    size_t start;
    Text observed,proposed;
    unsigned distance;
    Verdict result;
    bool whole;
};

struct Score {
    using Key=std::tuple<bool,unsigned,unsigned>;
    std::array<std::uint64_t,676> openings{};
    std::array<std::uint64_t,676> words{};
    std::map<Key,std::uint64_t> records;
    std::map<std::pair<bool,unsigned>,std::set<Text>> distinct;
    std::vector<Found> examples;

    void add(Score& other) {
        for (unsigned j=0;j<676;++j) {
            openings[j]+=other.openings[j];
            words[j]+=other.words[j];
        }
        for (auto const& [k,n]:other.records) records[k]+=n;
        for (auto& [k,values]:other.distinct) distinct[k].merge(values);
        examples.insert(examples.end(),other.examples.begin(),other.examples.end());
    }

    void examine(Inventory const& test, View doc, View text, unsigned radius, passages::Text const* spaced=nullptr) {
        for (size_t i=0;i+32<=text.size();++i) {
            auto y=text.substr(i,32);
            size_t j=symbol(y[0])*26+symbol(y[1]);
            ++openings[j];
            bool whole=spaced && spaced->whole(i,32);
            if (whole) ++words[j];
            auto lower=miss(y);
            if (lower>radius) continue;
            Mask seen=0;
            for (unsigned d=lower;d<=radius;++d) {
                Mask observed=0;
                atDistance(y,d,[&](Text const& attempt) {
                    auto answer=test.check(attempt);
                    observed|=answer.methods;
                    if (answer.has(Five) || answer.has(PlusFive) ||
                        (!d && (answer.has(Cycle) || answer.has(PlusCycle) || answer.has(Bridge))))
                        examples.push_back({Text(doc),i+1,Text(y),attempt,d,answer,whole});
                });
                for (auto m=observed&~seen;m;m&=m-1) {
                    unsigned method=std::countr_zero(m);
                    for (unsigned full=0;full<=unsigned(whole);++full) {
                        ++records[{bool(full),d,method}];
                        if (!d) distinct[{bool(full),method}].emplace(y);
                    }
                }
                seen|=observed;
            }
        }
    }
};

void scan(Score& data, Inventory const& test, language::Documents const& books) {
    std::vector<Score> parts(books.size());
    #pragma omp parallel for schedule(dynamic)
    for (long i=0;i<long(books.size());++i)
        parts[i].examine(test,std::to_string(i+1),books[i],1);
    for (auto& s:parts) data.add(s);
}

struct Output {
    std::ofstream starts,examples,scores;
    Output(Path const& out) : starts(out/"starts.tsv"), examples(out/"passages.tsv"), scores(out/"inverse.tsv") {
        starts<<"group\tproper\tfirst\tcount\n";
        examples<<"group\tdoc\tstart\twhole\tdistance\tobserved\tproposed\tflags\tK\tK_padded\n";
        scores<<"group\tproper\ttrials\tmethod\tdistance\tintervals\texact_strings\n";
    }

    void write(Text const& group,Score& s,unsigned radius) {
        for (bool full:{false,true}) {
            auto const& openings=full?s.words:s.openings;
            std::uint64_t n=0;
            for (unsigned i=0;i<676;++i) if (openings[i]) {
                n+=openings[i];
                starts<<group<<'\t'<<full<<'\t'<<char('A'+i/26)<<char('A'+i%26)<<'\t'<<openings[i]<<'\n';
            }
            if (!n) continue;
            for (unsigned j=0;j<Methods;++j) for (unsigned d=0;d<=radius;++d) {
                scores<<group<<'\t'<<full<<'\t'<<n<<'\t'<<runs::inverse::names[j]<<'\t'<<d<<'\t'
                      <<s.records[{full,d,j}]<<'\t';
                if (!d) scores<<s.distinct[{full,j}].size();
                scores<<'\n';
            }
        }
        for (auto const& r:s.examples) {
            examples<<group<<'\t'<<r.doc<<'\t'<<r.start<<'\t'<<r.whole<<'\t'<<r.distance<<'\t'
                    <<r.observed<<'\t'<<r.proposed<<'\t'<<r.result.methods;
            for (auto m:r.result.choices) {
                examples<<'\t';
                for (;m;m&=m-1) examples<<char('A'+std::countr_zero(m));
            }
            examples<<'\n';
        }
    }

    void finish() {
        starts.close();
        examples.close();
        scores.close();
        if (!starts || !examples || !scores) throw std::runtime_error("Failed to save results");
    }
};
}

int main(int argc,char** argv) {
    if (argc!=5) throw std::invalid_argument("Expected solutions, inputs, output and mode");
    Path inputs=argv[2], out=argv[3];
    auto source=counts(argv[1]);
    Inventory test(source[1],source[2]);
    std::filesystem::create_directories(out);
    Output report(out);
    std::map<Text,Score> data;
    View mode=argv[4];
    if (mode!="author" && mode!="all" && mode!="sources") throw std::invalid_argument("Unknown collection");
    unsigned radius=mode=="author"?4:1;
    for (auto const& s:passages::load((inputs/"texts.tsv").string())) {
        auto group=kind(s.name);
        if (mode=="author" && group!="earlier" && group!="later" && group!="z408" && group!="z340") continue;
        data[group].examine(test,s.name,s.letters,radius,&s);
    }
    if (mode=="all") {
        language::Sources books(inputs);
        scan(data["brown-train"],test,books.train);
        scan(data["brown-held"],test,books.held);
        scan(data["books"],test,language::general(inputs));
    }
    for (auto& [name,result]:data) report.write(name,result,radius);
    report.finish();
}
