#include "panel.hpp"
#include <iostream>
#include <iomanip>

using namespace emission;

struct JointPrediction {
    using Row=std::array<double,26>;
    std::array<Row,5> scores{};
    double total{};
    Batches batches;

    void update(std::array<Row,5> const& posterior,double mass) {
        for (unsigned i=0;i<5;++i) for (unsigned c=0;c<26;++c) scores[i][c]+=posterior[i][c]*mass;
        total+=mass;
        batches.add(mass);
    }
};

struct Trial {
    Pair pair;
    unsigned model;
    uint64_t seed;
};

int main(int argc,char** argv) {
    if (argc!=7) throw std::invalid_argument("Expected corpus span examples particles batches seed");
    auto span=std::stoi(argv[2]),samples=std::stoi(argv[3]),n=std::stoi(argv[4]),blocks=std::stoi(argv[5]);
    if (samples<1 || n<1 || blocks<2) throw std::invalid_argument("Invalid sample sizes");
    auto language=linkage::model("build/inputs",argv[1],span);
    std::vector<Settings> settings={Settings("z408"),Settings("z340")};
    std::mt19937_64 rng(std::stoull(argv[6]));
    std::vector<Trial> work;
    for (std::string code:{"z408","z340"}) {
        for (auto const& item:examples(code,samples))
            for (unsigned j=0;j<4;++j) work.push_back({item,j,rng()});
    }
    std::vector<std::string> output(work.size());
    #pragma omp parallel for schedule(dynamic,1)
    for (unsigned t=0;t<work.size();++t) {
        auto const& trial=work[t];
        auto const& s=settings[trial.model/2];
        auto e=trial.model%2?1:s.solved;
        auto const& pair=trial.pair;
        std::string common;
        for (char c:Observation(pair.x,"").labels)
            if (pair.y.find(c)!=pair.y.npos) common+=c;
        if (common.size()!=5) throw std::logic_error("Wrong control");
        Kernel k(language,s.capacity);
        Wheels w(e);
        Filter filter(k,n);
        JointPrediction score;
        std::mt19937_64 generator(trial.seed);
        auto obs=pair.reading();
        std::array<unsigned,5> indices{};
        for (unsigned j=0;j<5;++j) indices[j]=obs.labels.find(common[j]);
        for (int b=0;b<blocks;++b) {
            std::array<JointPrediction::Row,5> posterior{};
            auto f=filter.run(w,obs,generator(),[&](auto const& state,double p){
                for (unsigned i=0;i<5;++i) posterior[i][state.key[indices[i]]/width]+=p;
            });
            score.update(posterior,std::exp(f.pair));
        }
        std::ostringstream out;
        out<<std::setprecision(10);
        for (unsigned j=0;j<5;++j) {
            auto const& field=score.scores[j];
            char truth=pair.first[pair.x.find(common[j])];
            if (truth!=pair.second[pair.y.find(common[j])]) throw std::logic_error("Inconsistent letters");
            unsigned a=truth-'A';
            unsigned top=std::max_element(field.begin(),field.end())-field.begin();
            unsigned better=0,tied=0;
            double brier=0;
            for (unsigned c=0;c<26;++c) {
                better+=field[c]>field[a];
                tied+=field[c]==field[a];
                auto error=field[c]/score.total-(a==c);
                brier+=error*error;
            }
            out<<pair.cipher<<'\t'<<pair.start<<'\t'<<pair.finish<<'\t'<<s.model<<'\t'<<e<<'\t'
               <<common[j]<<'\t'<<truth<<'\t'<<char('A'+top)<<'\t'<<field[top]/score.total<<'\t'
               <<field[a]/score.total<<'\t'<<better+1<<'\t'<<tied<<'\t'<<brier<<'\t'
               <<score.batches.rse()<<'\t'<<score.batches.share()<<'\n';
        }
        output[t]=std::move(out).str();
    }
    std::cout<<"source\tx\ty\tcapacity\terror\tsign\tactual\tguess\tconfidence\tactual_mass\trank\ttied\tbrier"
               "\trelative_se\tmax_share\n";
    for (auto const& v:output) std::cout<<v;
}
