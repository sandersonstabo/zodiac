#include "relabel.hpp"
#include "weigh.hpp"
#include <sstream>

namespace turns {
using Row=std::array<Tally,4>;

class Assessment {
    Grouping groups;
    std::vector<Row> scores;
    uint32_t referenceSet{};
    std::array<double,4> baseline{};

public:
    Assessment(std::string const& x,Text const& data) {
        Weights books(Chain(data,0)),writer(Chain(data,.25));
        const auto reference=number("IAMONLY");
        auto values=[&](uint64_t id) -> std::array<double,4> {
            return {books(id,1),books(id,2),writer(id,1),writer(id,2)};
        };
        baseline=values(reference);
        unsigned count=0;
        groups.index(x,[&](uint64_t text,uint32_t id) {
            if (text==reference) referenceSet=id;
            if (id==scores.size()) scores.emplace_back();
            auto p=values(text);
            for (unsigned j=0;j<4;++j) scores[id][j].include(p[j],baseline[j],text);
            ++count;
        });
        if (count!=5577676) throw std::logic_error("Incomplete phrase coverage");
        std::cerr<<groups.keys.size()<<" key classes and "<<groups.sets.size()<<" groups\n";
    }

    std::string run(std::string const& x,Trials const& t) const {
        auto table=std::make_unique<Plane>(x,t.text);
        Row row{};
        bool eligible=false;
        groups.filter(*table,[&](size_t i) {
            eligible |= i==referenceSet;
            for (unsigned j=0;j<4;++j) row[j].combine(scores[i][j]);
        });
        std::ostringstream out;
        out<<std::setprecision(16);
        for (unsigned j=0;j<4;++j) {
            auto const& r=row[j];
            out<<t.mode<<'\t'<<t.id<<'\t'<<t.text<<'\t'<<(j<2?"books":"writer")<<'\t'<<rules[1+j%2]
               <<'\t'<<r.count<<'\t'<<eligible<<'\t'<<r.better<<'\t'<<r.ties<<'\t'<<r.sum/baseline[j]
               <<'\t'<<(r.count?r.best/r.sum:0)<<'\t'<<(eligible?baseline[j]/r.sum:0)
               <<'\t'<<(r.count?phrase(r.bestText):"-")<<'\n';
        }
        return out.str();
    }
};
}

int main(int argc,char** argv) {
    using namespace turns;
    if (argc!=4) throw std::invalid_argument("Expected PG-19 tokens, writer documents, trials per sample");
    std::string x=read_pattern("z13").symbols,y=read_pattern("z32").symbols;
    Text data;
    data.read(argv[1],false);
    data.read(argv[2],true);
    for (char c='A';c<='Z';++c) data.append(std::string(1,c),false);
    Assessment experiment(x,data);
    auto orders=arrangements(x,y,std::stoul(argv[3]));
    std::cout<<"family\trun\tlong\tlanguage\tcontext\ttexts\teligible\tbetter\tties\trelative_mass\tbest_fraction\tref_fraction\tbest\n";
    #pragma omp parallel for ordered schedule(dynamic)
    for (size_t i=0;i<orders.size();++i) {
        auto lines=experiment.run(x,orders[i]);
        #pragma omp ordered
        {
            std::cout<<lines;
            if (i%32==0) {
                std::cout.flush();
                std::cerr<<i+1<<"/"<<orders.size()<<'\n';
            }
        }
    }
}
