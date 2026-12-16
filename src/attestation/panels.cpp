#include "panels.hpp"
#include <filesystem>
#include <fstream>

namespace attestation::panels {
using Folder=std::filesystem::path;

struct Route {
    std::string x, shortX,u;
};

void compare(Folder const& in) {
    Panel panel(32);
    std::ifstream source(in/"forms.txt"),cases(in/"routes.txt");
    std::string word;
    while (source>>word) panel.add(word);
    std::vector<Route> tests;
    Route t;
    while (cases>>t.x) {
        if (!(cases>>t.shortX>>t.u)) throw std::invalid_argument("Incomplete route");
        tests.push_back(t);
    }
    if (!cases.eof() || !source.eof() || tests.empty()) throw std::runtime_error("Missing experiment");
    for (auto const& g:panel.pool)
        if (g.words.empty()) throw std::runtime_error("Missing source length");
    panel.index();
    std::ofstream out(in/"trials.tsv");
    std::array<View,5> actions{"same","drop","replace","insert","swap"};
    constexpr size_t step=48;
    for (size_t i=0;i<tests.size();i+=step) {
        size_t n=std::min(step,tests.size()-i);
        std::vector<Ledger> history(n);
        #pragma omp parallel for schedule(dynamic)
        for (size_t j=0;j<n;++j) {
            auto const& r=tests[i+j];
            history[j]=panel.evaluate(r.x,r.shortX,r.u);
        }
        for (size_t j=0;j<n;++j) {
            auto& h=history[j];
            out<<i+j<<'\t'<<h.functional<<'\t'<<h.entries.size()<<'\n';
            for (auto e:h.entries)
                out<<e.word<<'\t'<<actions[static_cast<size_t>(e.edit)]<<'\t'<<e.site<<'\t'<<e.glyph<<'\t'
                   <<e.printed<<'\t'<<e.projected<<'\n';
        }
        if (!out) throw std::runtime_error("Cannot write trials");
    }
    if (!out.flush()) throw std::runtime_error("Incomplete trials");
}
}

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    attestation::panels::compare(argv[1]);
}
