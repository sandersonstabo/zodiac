#include "gaps.hpp"
#include <iomanip>
#include <iostream>

using namespace emission;
using namespace emission::gaps;

struct Trial {
    Site site;
    unsigned setting;
    uint64_t seed;
};

std::vector<Trial> listTrials(Text const& sample,uint64_t seed) {
    std::vector<Trial> trials;
    std::mt19937_64 gen(seed);
    for (auto source : {"target","z408","z340"}) {
        bool target=View(source)=="target";
        if ((sample=="target")!=target) continue;
        auto cases=target?std::vector<Site>{{examples("target",1).front(),0,25}}:known(source);
        for (auto const& s:cases)
            for (unsigned j:{0,1})
                trials.push_back({s,j,gen()});
    }
    return trials;
}

void emit(unsigned job,Trial const& trial,Settings const& settings,std::vector<Events> const& sample) {
    auto const& s=trial.site;
    auto const& r=s.pair;
    auto leaders=leading(sample,r.first.empty()?64:1);
    for (unsigned i=0;i<sample.size();++i) {
        auto const& row=sample[i];
        std::cout<<job<<'\t'<<r.cipher<<'\t'<<r.start<<'\t'<<r.finish<<'\t'<<s.a+1<<'\t'<<s.b+1<<'\t'
                 <<s.candidates<<'\t'<<distinct(r.x)<<'\t'<<distinct(r.y)<<'\t'
                 <<trial::common(r.x,r.y).size()<<'\t'<<settings.model<<'\t'
                 <<(r.first.empty()?-1:int(s.possible(settings.capacity)))<<'\t'
                 <<s.left()<<'\t'<<s.right()<<'\t'<<trial.seed<<'\t'<<i<<'\t'<<row.log;
        for (auto p:row.mass) std::cout<<'\t'<<p;
        std::cout<<'\t';
        char sep=0;
        for (unsigned code:leaders) {
            if (sep) std::cout<<sep;
            std::cout<<decode(code)<<'='<<row.weight(code);
            sep=',';
        }
        std::cout<<'\n';
    }
    std::cout.flush();
}

int main(int argc,char** argv) {
    if (argc<7 || argc>9)
        throw std::invalid_argument("Expected corpus span particles groups seed sample [start [end]]");
    auto model=linkage::model("build/inputs",argv[1],std::stoi(argv[2]));
    unsigned n=std::stoul(argv[3]),groups=std::stoul(argv[4]),start=argc>=8?std::stoul(argv[7]):0;
    Text kind=argv[6];
    if (kind!="target" && kind!="known") throw std::invalid_argument("Unrecognized sample");
    auto work=listTrials(kind,std::stoull(argv[5]));
    unsigned limit=argc==9?std::stoul(argv[8]):work.size();
    if (!n || groups<2 || groups%2 || start>=limit || limit>work.size())
        throw std::invalid_argument("Invalid run size");
    std::array<Settings,2> settings{Settings("z408"),Settings("z340")};
    if (!start || argc==9) {
        std::cout<<"job\tcode\tstart\tpartner\tx\ty\tcandidates\tnx\tny\tlinks\tinventory\tsupported"
                    "\tleft\tright\tseed\tblock\tlog";
        for (auto label:labels) std::cout<<'\t'<<label;
        std::cout<<"\tleaders\n";
    }
    std::cout<<std::setprecision(15);
    #pragma omp parallel
    {
        Population<State> particles(n);
        #pragma omp for ordered schedule(dynamic,1)
        for (unsigned i=start;i<limit;++i) {
            auto const& job=work[i];
            auto const& setting=settings[job.setting];
            auto data=job.site.pair.reading();
            Project extract(data,job.site);
            Kernel kernel(model,setting.capacity);
            Wheels pool(setting.solved);
            std::mt19937_64 seeds(job.seed);
            std::vector<Events> result(groups);
            for (auto& row:result) {
                auto m=constrained(kernel,pool,particles,data,seeds(),[&](State const& s,double w){
                    extract.add(row,s,w);
                });
                row.log=m.pair;
                row.verify();
            }
            #pragma omp ordered
            emit(i,job,setting,result);
        }
    }
}
