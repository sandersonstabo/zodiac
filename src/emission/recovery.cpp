#include "trial.hpp"
#include <iostream>
#include <iomanip>

using namespace emission;

struct Task {
    size_t pair,setting;
    int rotation;
    uint64_t seed;
};

int main(int argc,char** argv) {
    if (argc<6 || argc>8)
        throw std::invalid_argument("Expected corpus span particles blocks seed [start [capacity ratio or exchanges]]");
    bool exchanged=argc==8 && std::string_view(argv[7])=="exchanges";
    auto changes=trial::Exchange::alternatives();
    unsigned ratio=argc==8 && !exchanged?std::stoul(argv[7]):0;
    if (ratio && ratio!=4 && ratio!=2) throw std::invalid_argument("Expected ratio 2 or 4");
    auto n=std::stoul(argv[3]),blocks=std::stoul(argv[4]);
    if (!n || blocks<2 || blocks%2) throw std::invalid_argument("Need positive particle count and even blocks");
    auto p=linkage::model("build/inputs",argv[1],std::stoi(argv[2]));
    std::mt19937_64 random(std::stoull(argv[5]));
    std::vector<trial::Case> pairs;
    std::vector<Settings> settings;
    for (auto const& code:{"z408","z340"}) {
        settings.emplace_back(code);
        auto rows=trial::examples(code);
        pairs.insert(pairs.end(),rows.begin(),rows.end());
    }
    std::vector<Task> tasks;
    for (size_t i=0;i<pairs.size();++i)
        for (size_t s=0;s<settings.size();++s) {
            if (ratio && settings[s].model==pairs[i].pair.cipher) continue;
            int count=exchanged?int(changes.size()):5;
            for (int j=!exchanged && pairs[i].primary?-1:0;j<count;++j) tasks.push_back({i,s,j,random()});
        }
    auto start=argc>=7?std::stoul(argv[6]):0;
    if (start>=tasks.size()) throw std::invalid_argument("Invalid start");
    if (!start)
        std::cout<<"code\tstart\tpartner\ttier\tprimary\tmodel\tsupported\t"<<(exchanged?"order":"rotation")
                 <<"\tlogp\trse\tmax_share\tindex\t"<<(exchanged?"site":"linked")
                 <<"\ttruth\ttop\trank\tfirst\tsecond\tprobability\tpeak\tscore\ttv\n";
    std::cout<<std::setprecision(12);
    #pragma omp parallel
    {
        Population<Restricted> particles(n);
        Population<State> adaptive(n);
        #pragma omp for schedule(dynamic,1) ordered
        for (size_t i=start;i<tasks.size();++i) {
            auto const& [which,s,rotation,seed]=tasks[i];
            auto const& item=pairs[which];
            auto const& pair=item.pair;
            auto const& model=settings[s];
            auto links=trial::common(pair.y,pair.x);
            auto data=exchanged?Observation(pair.x,changes.at(rotation).apply(pair.y,links)):item.data(rotation);
            int order=exchanged?int(changes.at(rotation).code()):rotation;
            Kernel k(p,model.capacity);
            trial::Evidence result;
            if (ratio) {
                Adaptive pool(model.solved,ratio);
                result=trial::adapt(k,pool,data,adaptive,blocks,seed);
            } else result=trial::recover(k,model.solved,data,particles,blocks,seed);
            auto const& prob=result.joint;
            #pragma omp ordered
            {
                for (unsigned j=0;j<8;++j) {
                    char name=data.labels.at(j);
                    char letter=pair.first.at(pair.x.find(name));
                    auto m=result.score(j,letter);
                    std::cout<<pair.cipher<<'\t'<<pair.start<<'\t'<<pair.finish<<'\t'<<int(item.tier)+1<<'\t'
                        <<item.primary<<'\t'<<model.model<<'\t'<<(ratio!=0 || item.possible(model.capacity))<<'\t'<<order<<'\t'
                        <<prob.logMean()<<'\t'<<prob.rse()<<'\t'<<prob.share()<<'\t'<<j+1<<'\t'
                        <<(links.find(name)==links.npos?0:exchanged?links.find(name)+1:1)
                        <<'\t'<<letter<<'\t'<<char('A'+m.winner)<<'\t'<<m.rank<<'\t'
                        <<char('A'+m.first)<<'\t'<<char('A'+m.second)<<'\t'<<m.truth<<'\t'<<m.highest<<'\t'
                        <<m.cross<<'\t'<<m.distance<<'\n';
                }
                std::cout.flush();
            }
        }
    }
}
