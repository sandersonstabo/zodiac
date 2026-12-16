#include "cuts.hpp"

#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <tuple>

namespace attestation {
struct Document {
    std::string source;
    std::string id;
    std::string text;
    std::vector<uint8_t> edge;

    Document(std::string group, std::string code, std::string_view words):
        source(std::move(group)),id(std::move(code)),edge{1} {
        text.reserve(words.size());
        edge.reserve(words.size()+1);
        for (char c : words) {
            if (c == ' ') edge.back() = 1;
            else if (c >= 'A' && c <= 'Z') {
                text.push_back(c);
                edge.push_back(0);
            } else throw std::invalid_argument("Invalid word field");
        }
        if (text.empty()) throw std::invalid_argument("Empty document");
        edge.back() = 1;
    }
};

struct Summary {
    uint64_t cuts = 0;
    uint64_t present = 0;
    uint64_t exact = 0;
};

struct Report {
    std::map<std::tuple<std::string,size_t,bool>,Summary> counts;
    std::string records;
};

Report inspect(Document const& doc) {
    Report result;
    std::ostringstream rows;
    std::string_view text = doc.text;
    for (size_t n : {12,13,14}) {
        Summary* bucket[2]{&result.counts[{doc.source,n,false}],&result.counts[{doc.source,n,true}]};
        for (size_t i = 0; i+n <= text.size(); ++i) {
            bool whole = doc.edge[i] && doc.edge[i+n];
            auto& b = *bucket[whole];
            ++b.cuts;
            auto span = text.substr(i,n);
            if (span[0] != 'O' && span[n-2] != 'O' && (n != 14 || span[1] != 'O')) continue;
            auto hits = near(span);
            if (hits.empty()) continue;
            ++b.present;
            b.exact += n == 13 && predicted(span);
            for (auto const& [x,m] : hits)
                for (auto const& rule : rules) {
                    if (auto options = rule.accept(x)) {
                        rows << doc.source << '\t' << doc.id << '\t' << i+1 << '\t' << whole
                            << '\t' << span << '\t' << names[int(m.operation)] << '\t' << m.position
                            << '\t' << x << '\t' << label(rule.form) << '\t' << rule.expanded
                            << '\t' << (rule.extend ? 6 : 5) << '\t' << symbols(options) << '\n';
                    }
                }
        }
    }
    result.records = rows.str();
    return result;
}

void scan(std::filesystem::path inputs, std::filesystem::path out) {
    std::ifstream data(out/"documents.tsv"), books(inputs/"general-words.txt");
    if (!data || !books) throw std::invalid_argument("Missing prepared inputs");
    std::ofstream records(out/"matches.tsv"), summary(out/"spans.tsv");
    std::string line, group, doc, words;
    records << "group\tdocument\tstart\twhole\tspan\toperation\tposition\tx\tform\tpad\twidth\toptions\n";
    summary << "group\tlength\twhole\tspans\tnear\texact\n";
    std::map<std::tuple<std::string,size_t,bool>,Summary> counts;
    std::vector<Document> batch;
    auto flush = [&]() {
        std::vector<Report> reports(batch.size());
        #pragma omp parallel for schedule(dynamic,1)
        for (size_t i = 0; i < batch.size(); ++i) reports[i] = inspect(batch[i]);
        for (auto& r : reports) {
            for (auto [k,s] : r.counts) {
                auto& b = counts[k];
                b.cuts += s.cuts;
                b.present += s.present;
                b.exact += s.exact;
            }
            records << r.records;
        }
        batch.clear();
    };
    std::getline(data,line);
    if (line != "group\tdocument\twords") throw std::runtime_error("Invalid document table");
    size_t loaded = 0;
    while (std::getline(data,line)) {
        std::istringstream stream(line);
        if (!std::getline(stream,group,'\t') || !std::getline(stream,doc,'\t') || !std::getline(stream,words))
            throw std::invalid_argument("Bad source row");
        batch.emplace_back(group,doc,words);
        ++loaded;
    }
    if (!data.eof() || loaded != 409) throw std::invalid_argument("Incomplete source table");
    flush();
    size_t index = 0;
    while (std::getline(books,line)) {
        if (index % 97 != 0) batch.emplace_back("books",std::to_string(index+1),line);
        ++index;
        if (batch.size() == 64) flush();
    }
    if (!books.eof() || index != 1244) throw std::invalid_argument("Incomplete books");
    flush();
    for (auto& [k,s] : counts) {
        auto& [g,n,w] = k;
        summary << g << '\t' << n << '\t' << w << '\t' << s.cuts << '\t' << s.present << '\t' << s.exact << '\n';
    }
    if (!records.flush() || !summary.flush()) throw std::runtime_error("Output error");
}
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    attestation::scan(argv[1],argv[2]);
}
