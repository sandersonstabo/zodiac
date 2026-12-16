#include "visible.hpp"
#include "dictionary.hpp"
#include "../rotation.hpp"
#include "../reading.hpp"
#include <fstream>
#include <iomanip>
#include <sstream>
#include <set>

namespace attestation::fills {
using namespace visible;

struct Candidate {
    std::string flags, x, original, order, reading;
    bool exact;

    std::string project(View route, View visible) const {
        std::string text;
        for (auto c:route) {
            auto i=order.find(c);
            text+=(i==View::npos || visible.find(c)==View::npos) ? '?' : reading[i];
        }
        return text;
    }
};

std::vector<Candidate> read(Folder const& rows) {
    std::ifstream f(rows);
    std::string line;
    if (!std::getline(f,line)) throw std::invalid_argument("Missing header");
    bool corrected=line=="index\tx\toriginal\tcorrected\treading";
    if (!corrected && !line.starts_with("flags\tobserved\tx\torder\tgaps\treading\texact\t"))
        throw std::invalid_argument("Expected survivor table");
    std::vector<Candidate> entries;
    while (std::getline(f,line)) {
        std::istringstream s(line);
        Candidate q;
        if (corrected) {
            if (!(s>>q.flags>>q.x>>q.original>>q.order>>q.reading) || (s>>std::ws).peek()!=EOF)
                throw std::invalid_argument("Invalid sign correction");
            q.exact=true;
            entries.push_back(q);
            continue;
        }
        size_t gaps;
        bool observed,p,a,b;
        if (!(s>>q.flags>>observed>>q.x>>q.order>>gaps>>q.reading>>q.exact>>p>>a>>b))
            throw std::invalid_argument("Invalid survivor");
        q.original=q.order;
        if (observed || q.exact) entries.push_back(q);
    }
    if (!f.eof() || entries.empty()) throw std::invalid_argument("Missing survivors");
    return entries;
}

using Key=std::array<char,128>;

void bindText(Key& k, View signs, View text) {
    if (signs.size()!=text.size()) throw std::invalid_argument("Length mismatch");
    for (size_t i=0;i<signs.size();++i) {
        char& c=k.at(signs[i]);
        if ((c && c!=text[i]) || !uppercase(text[i])) throw std::invalid_argument("Broken key");
        c=text[i];
    }
}

bool fits(Key const& k, View x, View y) {
    std::array<std::string,26> classes;
    for (size_t c=0;c<k.size();++c)
        if (k[c] && (x.find(char(c))!=View::npos || y.find(char(c))!=View::npos))
            classes[k[c]-'A']+=static_cast<char>(c);
    for (auto& g:classes)
        if (g.size()>1 && !rotations_fit(g,x,y)) return false;
    return true;
}

struct Total {
    size_t count=0, simple=0;
    std::array<size_t,4> exact{},more{};
    double mass=0,best=0;
    std::string winner="-";

    void add(View u,double p,Weights const& values) {
        ++count;
        simple+=std::popcount(letters(u))==8;
        for (int i=0;i<4;++i) {
            exact[i]+=values[i].edits==0;
            more[i]+=values[i].edits==1;
        }
        mass+=p;
        if (best<p || (best==p && u<winner)) {
            best=p;
            winner=u;
        }
    }
};

void grade(Folder const& data,Folder const& terms, Folder const& rows,Folder const& out) {
    auto cases=read(rows);
    auto x=read_pattern("z13").symbols,y=read_pattern("z32").symbols;
    std::filesystem::create_directories(out);
    auto dict=compile(data,terms,out);
    language::Sources corpus(data);
    language::Model en(corpus.train),au(corpus.letters);
    language::Mixture model{en,au,en};
    std::ofstream summary(out/"compatible.tsv"),proposals(out/"patterns.tsv"),parses(out/"parses.tsv");
    summary<<"flags\treading\troute\tmask\tcriterion\tcount\tsimple\twinner\tprobability\tmass";
    proposals<<"mask\texactSources\tsigns\treason\n";
    parses<<"flags\treading\troute\tx\tjoint\tboth\tink\tlexicon\tlimited\tedits\tprice\twords\n";
    for (auto k:{"early","earlyLimited","union","unionLimited"}) summary<<'\t'<<k<<"Exact\t"<<k<<"More";
    summary<<'\n'<<std::setprecision(15);
    parses<<std::setprecision(15);
    std::map<std::pair<std::string,std::string>,int> patterns;
    for (auto& q:cases) {
        if (!std::ranges::is_permutation(q.original,y) || !std::ranges::is_permutation(q.x,x))
            throw std::invalid_argument("Mismatched signs");
        Key base{};
        bindText(base,q.order,q.reading);
        for (auto const& route:{x,q.x}) {
            Puzzle puzzle(route,q.project(route,q.original));
            auto pinned=q.project(route,q.order);
            patterns[{puzzle.text,route}]+=q.exact;
            std::array<Total,4> stats;
            puzzle.enumerate(puzzle.known,[&](View u){
                for (size_t i=0;i<route.size();++i)
                    if (base[route[i]] && base[route[i]]!=u[i]) return;
                auto k=base;
                bindText(k,route,u);
                bool good=fits(k,route,q.order);
                bool both=good && fits(k,route==x?q.x:x,q.order);
                bool ink=fits(k,x,y);
                if (!good) return;
                auto ratings=evaluate(model,dict,u);
                double p=-ratings[5].cost;
                for (int i=0;i<4;++i)
                    if (i==0 || (i==1 && both) || (i==2 && both && ink) || (i==3 && std::popcount(letters(u))==8))
                        stats[i].add(u,p,ratings);
                if (ratings[0].edits<=1 || ratings[2].edits==0 || ratings[3].edits<=1) {
                    Analysis words(dict,u);
                    for (size_t r:{0,2}) for (bool limited:{false,true}) {
                        auto t=words.best(r,limited);
                        if (!t.allowed()) continue;
                        parses<<q.flags<<'\t'<<q.reading<<'\t'<<route<<'\t'<<u<<'\t'<<good<<'\t'<<both<<'\t'<<ink<<'\t'
                            <<vocabularies[r]<<'\t'<<limited<<'\t'<<int(t.edits)<<'\t'<<t.cost<<'\t'<<words.split(t)<<'\n';
                    }
                }
            });
            constexpr std::array<View,4> names{"joint","both","robust","simple"};
            for (size_t i=0;i<4;++i) {
                auto& t=stats[i];
                summary<<q.flags<<'\t'<<q.reading<<'\t'<<route<<'\t'<<pinned<<'\t'<<names[i]<<'\t'
                       <<t.count<<'\t'<<t.simple<<'\t'<<t.winner<<'\t'<<t.best<<'\t'<<t.mass;
                for (size_t j=0;j<4;++j) summary<<'\t'<<t.exact[j]<<'\t'<<t.more[j];
                summary<<'\n';
            }
        }
    }
    for (auto& [p,n]:patterns) proposals<<p.first<<'\t'<<n<<'\t'<<p.second<<"\tsurvivor\n";
    if (!summary.flush() || !proposals.flush() || !parses.flush()) throw std::runtime_error("Missing grade outputs");
}
}

int main(int argc,char** argv) {
    if (argc!=5) return 2;
    attestation::fills::grade(argv[1],argv[2],argv[3],argv[4]);
}
