#include "vocabulary.hpp"
#include "solver.hpp"
#include <cmath>
#include <iomanip>
#include <iostream>
#include <sstream>

namespace spacing {
struct Trial {
    std::string source;
    unsigned index, pattern;
    std::string mask, truth;
};

std::vector<Trial> load(std::istream& input) {
    std::vector<Trial> rows;
    std::string line;
    while (std::getline(input,line)) {
        Trial t;
        std::istringstream row(line);
        std::string extra;
        if (!(row >> t.source >> t.index >> t.pattern >> t.mask >> t.truth) || row >> extra)
            throw std::invalid_argument("Expected source, position, pattern, observation and target");
        auto n = t.mask.size();
        if ((n != 13 && n != 32) || !std::ranges::all_of(t.mask,[](char c){return capital(c) || c=='.';})
            || t.mask.find('.') == std::string::npos)
            throw std::invalid_argument("Expected masked input");
        if (t.truth != "-") {
            if (t.truth.size() != n || !std::ranges::all_of(t.truth,capital))
                throw std::invalid_argument("Invalid target");
            for (size_t i = 0; i < n; ++i) if (t.mask[i] != '.' && t.mask[i] != t.truth[i])
                throw std::invalid_argument("Input contradicts target");
        }
        rows.push_back(std::move(t));
    }
    if (!input.eof() || rows.empty()) throw std::invalid_argument("Missing trials");
    return rows;
}

double logValue(Number const& x) {
    if (x <= 0) throw std::invalid_argument("Expected positive weight");
    long power;
    double mantissa = mpz_get_d_2exp(&power,x.get_mpz_t());
    return power*std::log(2.0)+std::log(mantissa);
}

std::string evaluate(Store& store, Trial const& t) {
    Window test(store,t.mask);
    auto const& a = test.paths().literal;
    auto const& b = test.paths().noisy(test.k());
    auto exact = test.inspect(a.display);
    auto other = a.display == b.display ? exact : test.inspect(b.display);
    bool known = t.truth != "-";
    auto truth = !known ? Counts{} : t.truth == a.display ? exact.chosen :
                 t.truth == b.display ? other.chosen : test.inspect(t.truth).chosen;
    std::ostringstream out;
    out << std::setprecision(14);
    for (bool adjust : {false,true}) {
        auto const& path = adjust ? b : a;
        auto const& split = adjust ? other : exact;
        Number mass = adjust ? test.noisyMass() : test.paths().total.literal;
        Number actual = adjust ? truth.score(test.k()) : truth.literal;
        Number chosen = adjust ? split.chosen.score(test.k()) : split.chosen.literal;
        Number upper = adjust ? split.other.joint : split.other.literal;
        Number latent = path.count;
        if (adjust && &path == &a) latent *= test.k();
        if (mass < chosen || chosen < latent || !latent || mass < actual ||
            (known && t.truth != path.display && upper < actual))
            throw std::logic_error("Inconsistent path bounds");
        out << t.source << '\t' << t.mask.size() << '\t' << t.index << '\t' << t.pattern << '\t' << test.gaps()
            << '\t' << (adjust ? "spelling" : "literal") << '\t' << t.mask << '\t'
            << path.display << '\t' << path.words << '\t' << (chosen > upper) << '\t';
        if (known) {
            size_t correct = 0;
            for (size_t i = 0; i < t.mask.size(); ++i)
                if (t.mask[i] == '.' && path.display[i] == t.truth[i]) ++correct;
            out << correct << '\t' << (path.display == t.truth) << '\t' << (actual > chosen)
                << '\t' << (logValue(mass)-logValue(actual)) << '\t' << actual;
        } else out << "-\t-\t-\t-\t-";
        out << '\t' << mass << '\t' << chosen << '\t' << upper << '\t' << latent << '\n';
    }
    return out.str();
}
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 4) return 1;
    auto trials = spacing::load(std::cin);
    auto tokens = spacing::data(argc,argv);
    spacing::Corpus corpus(tokens,{13,32});
    std::cerr << tokens.size() << " forms, " << corpus.tokens << " tokens, "
              << corpus.characters << " characters\n";
    std::cout << "source\twidth\tindex\tpattern\tgaps\tmodel\tmask\treading\tsegments\tcertified\tcorrect"
                 "\twhole\tbetter\tloss\ttarget\ttotal\tchosen\tbound\tpath\n";
    #pragma omp parallel
    {
        spacing::Store store(corpus);
        #pragma omp for schedule(dynamic,4) ordered
        for (size_t i = 0; i < trials.size(); ++i) {
            auto item = spacing::evaluate(store,trials[i]);
            #pragma omp ordered
            std::cout << item;
        }
    }
    return std::cout ? 0 : 2;
}
