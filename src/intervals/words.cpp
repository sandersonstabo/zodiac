#include "phrases.hpp"
#include "../reversal/phrases.hpp"
#include "../reversal/workers.hpp"
#include <iostream>

namespace intervals {
struct Summary {
    uint64_t cases = 0;
    Scores total, positive, ahead, equal;

    void visit(Scores s, Scores goal) {
        ++cases;
        total += s;
        positive += {s.exact>0,s.close>0};
        ahead += {s.exact>goal.exact,s.close>goal.close};
        equal += {s.exact==goal.exact,s.close==goal.close};
    }
};

std::ostream& operator<<(std::ostream& out, Scores s) {
    return out << '\t' << s.exact << '\t' << s.close;
}

void evaluate(Matrix const& matrix, std::string const& path, std::string const& sample, std::ostream& verify) {
    auto docs = reversal::documents(path,sample);
    std::vector<Marginal> local(reversal::workers());
    #pragma omp parallel for schedule(dynamic,1)
    for (unsigned i = 0; i<docs.size(); ++i) {
        auto& f = local[reversal::current()];
        reversal::phrases(docs[i],[&](reversal::Phrase const& phrase, unsigned) {f.observe(matrix,phrase.text);});
    }
    Marginal& all = local.front();
    for (unsigned j = 1; j<local.size(); ++j) all.add(local[j]);
    auto printed = Layout::read(read_pattern("z13").symbols);
    auto goal = all.scores(matrix,printed);
    unsigned index = Facts(printed).order;
    std::array<Summary,32> results;
    enumerate(13,[&](Layout const& item) {
        auto facts = Facts(item);
        auto scores = all.scores(matrix,item);
        unsigned flag = (facts.flags&15) | (facts.order==index?16:0);
        for (unsigned mask = flag;; mask = (mask-1)&flag) {
            results[mask].visit(scores,goal);
            if (!mask) break;
        }
    });
    for (unsigned j = 0; j<results.size(); ++j) {
        auto const& r = results[j];
        std::cout << sample << '\t' << all.windows << '\t' << j << '\t' << r.cases << goal
                  << r.total << r.positive << r.ahead << r.equal << '\n';
    }
    std::ifstream input("research/results/reversal/orders-"+sample+".tsv");
    if (!input) throw std::runtime_error("Missing baseline comparisons");
    std::string line;
    std::getline(input,line);
    unsigned count = 0;
    while (std::getline(input,line)) {
        auto i = line.find('\t');
        auto signs = line.substr(i+1,13);
        Scores s = all.scores(matrix,Layout::read(signs));
        for (unsigned j = 0; j<2; ++j) i = line.find('\t',i+1);
        auto exact = std::stoull(line.substr(i+1));
        for (unsigned j = 0; j<4; ++j) i = line.find('\t',i+1);
        auto close = std::stoull(line.substr(i+1));
        if (s.exact!=exact || s.close!=close) throw std::logic_error("Disagreement on "+sample+" "+signs);
        ++count;
    }
    if (count!=1024) throw std::logic_error("Incomplete baseline");
    verify << sample << ' ' << all.windows << " windows. Verified " << count << " orders\n";
}
}

int main(int argc, char** argv) {
    if (argc<3) throw std::invalid_argument("Expected a corpus directory and at least one sample");
    intervals::Matrix matrix;
    std::cout << "sample\twindows\tcriteria\tpatterns\texact\tnear\ttotal_exact\ttotal_near\tpositive_exact\tpositive_near"
              << "\tahead_exact\tahead_near\tequal_exact\tequal_near\n";
    for (int j = 2; j<argc; ++j) intervals::evaluate(matrix,argv[1],argv[j],std::cerr);
}
