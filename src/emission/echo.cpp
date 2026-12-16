#include "echo.hpp"
#include <iomanip>
#include <iostream>

using namespace emission;

struct Experiment {
    echo::Match match;
    unsigned setting;
    uint64_t seed;
};

std::vector<Experiment> agenda(std::string const& sample,uint64_t seed) {
    std::mt19937_64 rng(seed);
    std::vector<Experiment> all;
    if (sample=="solved") {
        for (unsigned j=0;j<2;++j)
            for (auto& m:echo::solved(j?"z340":"z408"))
                all.push_back({std::move(m),1-j,rng()});
    } else if (sample=="layout") {
        for (auto const& m:echo::layouts())
            for (unsigned j=0;j<2;++j) all.push_back({m,j,rng()});
    } else throw std::invalid_argument("Expected solved or layout");
    return all;
}

using Comparison=std::array<EstimatePair,2>;

void emit(unsigned job,Experiment const& item,Settings const& setting,std::vector<Comparison> const& observations) {
    auto const& m=item.match;
    auto const& p=m.pair;
    auto text=m.shortText(true);
    auto links=trial::common(p.x,p.y).size();
    auto support=m.source==echo::Source::layout?-1:int(m.supported(setting.capacity));
    for (unsigned j=0;j<observations.size();++j) {
        auto const& [before,after]=observations[j];
        for (auto z:{before.first,after.first,before.pair,after.pair})
            if (!std::isfinite(z)) throw std::runtime_error("Zero probability observation");
        std::cout<<job<<'\t'<<setting.model<<'\t'<<m.label()<<'\t'<<p.cipher<<'\t'<<p.start<<'\t'
                 <<p.finish<<'\t'<<m.base+1<<'\t'<<m.reverse<<'\t'<<m.offset+1<<'\t'<<m.candidates<<'\t'
                 <<echo::distinct(p.x)<<'\t'<<echo::distinct(p.y)<<'\t'<<links<<'\t'<<support<<'\t'
                 <<text<<'\t'<<item.seed<<'\t'<<j<<'\t'<<before.first<<'\t'<<after.first<<'\t'
                 <<before.pair<<'\t'<<after.pair<<'\n';
    }
    std::cout.flush();
}

int main(int argc,char** argv) {
    if (argc!=7 && argc!=8) throw std::invalid_argument("Expected corpus span particles groups seed sample [start]");
    auto model=linkage::model("build/inputs",argv[1],std::stoi(argv[2]));
    unsigned n=std::stoul(argv[3]),groups=std::stoul(argv[4]),start=argc==8?std::stoul(argv[7]):0;
    auto work=agenda(argv[6],std::stoull(argv[5]));
    if (!n || groups<2 || groups%2 || start>=work.size()) throw std::invalid_argument("Invalid simulation settings");
    std::array<Settings,2> settings{Settings("z408"),Settings("z340")};
    if (!start)
        std::cout<<"job\tinventory\tcondition\tcode\tstart\tpartner\tbase\treverse\toffset\tcandidates\tx_count\ty_count"
                   "\tlinks\tsupport\trepeated\tseed\tgroup\tplain_x\trepeated_x\tplain_joint\trepeated_joint\n";
    std::cout<<std::setprecision(14);
    #pragma omp parallel
    {
        Population<State> particles(n);
        #pragma omp for ordered schedule(dynamic,1)
        for (unsigned i=start;i<work.size();++i) {
            auto const& item=work[i];
            auto const& m=item.match;
            auto const& setting=settings[item.setting];
            auto y=m.pair.y;
            std::array<Observation,2> data{Observation(m.shortText(false),y),Observation(m.shortText(true),y)};
            Kernel kernel(model,setting.capacity);
            Wheels pool(setting.solved);
            std::mt19937_64 stream(item.seed);
            std::vector<Comparison> results(groups);
            for (auto& obs:results) {
                auto seed=stream();
                for (unsigned j=0;j<2;++j)
                    obs[j]=constrained(kernel,pool,particles,data[j],seed,[](State const&,double){});
            }
            #pragma omp ordered
            emit(i,item,setting,results);
        }
    }
}
