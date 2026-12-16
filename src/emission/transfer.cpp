#include "marginal.hpp"
#include "trial.hpp"
#include <iomanip>
#include <iostream>

using namespace emission;

struct Trial {
    size_t setting;
    unsigned ratio,rotation;
    uint64_t seed;
};

struct Block {
    trial::Prediction row{};
    double mass{};
};

template<class Pool>
Block run(Kernel const& k,Pool& pool,Population<State>& particles,Observation const& data,uint64_t seed) {
    Block result;
    auto project=[&](State const& key,double weight) {
        for (unsigned j=0;j<8;++j) result.row[j][key.key[j]/width]+=weight;
    };
    auto pair=constrained(k,pool,particles,data,seed,project);
    result.mass=std::exp(pair.pair);
    return result;
}

void report(std::string const& names,Settings const& s,unsigned ratio,unsigned rotation,
            std::vector<Block> const& blocks) {
    trial::Evidence evidence;
    for (unsigned i=0;i<blocks.size();++i) evidence.add(blocks[i].row,blocks[i].mass,i%2);
    auto const& b=evidence.joint;
    for (unsigned j=0;j<8;++j) {
        auto p=evidence.pooled.probabilities(j);
        auto a=evidence.halves[0].probabilities(j),d=evidence.halves[1].probabilities(j);
        double check=std::accumulate(p.begin(),p.end(),0.);
        if (std::abs(check-1)>1.e-9) throw std::runtime_error("Prediction does not sum to one");
        for (unsigned c=0;c<26;++c) {
            double sum=0;
            for (auto const& block:blocks) {
                double z=block.mass*(block.row[j][c]-p[c]);
                sum+=z*z;
            }
            double se=std::sqrt(sum*b.n/(b.n-1))/b.sum;
            std::cout<<s.model<<'\t'<<ratio<<'\t'<<rotation<<'\t'<<b.logMean()<<'\t'<<b.rse()<<'\t'
                     <<b.share()<<'\t'<<names[j]<<'\t'<<char('A'+c)<<'\t'<<p[c]<<'\t'<<se<<'\t'
                     <<a[c]<<'\t'<<d[c]<<'\n';
        }
    }
    std::cout.flush();
}

int main(int argc,char** argv) {
    if (argc!=6 && argc!=7)
        throw std::invalid_argument("Expected corpus span particles groups seed [start]");
    int span=std::stoi(argv[2]);
    unsigned n=std::stoul(argv[3]),groups=std::stoul(argv[4]),start=argc==7?std::stoul(argv[6]):0;
    if (!n || groups<2 || groups%2 || start>=31) throw std::invalid_argument("Bad simulation parameters");
    auto model=linkage::model("build/inputs",argv[1],span);
    auto pair=examples("target",1).at(0);
    std::vector<Settings> settings{Settings("z408"),Settings("z340")};
    std::mt19937_64 random(std::stoull(argv[5]));
    std::vector<Trial> work;
    for (unsigned s=0;s<2;++s)
        for (unsigned r:{0u,4u,2u}) for (unsigned j=0;j<5;++j) work.push_back({s,r,j,random()});
    auto names=Observation(pair.x,"").labels;
    auto links=trial::common(pair.x,pair.y);
    if (names.size()!=8 || links.size()!=5) throw std::invalid_argument("Unexpected sign pattern");
    std::cout<<std::setprecision(14);
    if (!start) {
        std::cout<<"inventory\tratio\trotation\tlogp\trse\tmax_share\tsign\tletter\tp\tse\tfirst\tsecond\n";
        Factorization f(model,pair.x,span<=4?"ANz0M":"ANz0MK",span<=4?"EK[":"E[");
        auto baseline=marginalize(f,{WheelTable(f,settings[0].capacity,settings[0].solved,1)}).front();
        for (auto name:names) for (unsigned c=0;c<26;++c) {
            auto p=baseline.scores.at(f.alphabet.find(name))[c]/baseline.mass;
            std::cout<<"alone\t0\t-1\t"<<std::log(baseline.mass)<<"\t0\t0\t"<<name<<'\t'<<char('A'+c)
                     <<'\t'<<p<<"\t0\t"<<p<<'\t'<<p<<'\n';
        }
        std::cout.flush();
        start=1;
    }
    for (unsigned i=start-1;i<work.size();++i) {
        auto [setting,ratio,rotation,seed]=work[i];
        auto const& s=settings[setting];
        Kernel k(model,s.capacity);
        Observation obs(pair.x,trial::shift(pair.y,links,rotation));
        std::mt19937_64 generator(seed);
        std::vector<uint64_t> seeds(groups);
        for (auto& value:seeds) value=generator();
        std::vector<Block> result(groups);
        #pragma omp parallel
        {
            Population<State> particles(n);
            #pragma omp for schedule(dynamic,1)
            for (unsigned j=0;j<groups;++j) {
                if (ratio) {
                    Adaptive pool(s.solved,ratio);
                    result[j]=run(k,pool,particles,obs,seeds[j]);
                } else {
                    Wheels pool(s.solved);
                    result[j]=run(k,pool,particles,obs,seeds[j]);
                }
            }
        }
        report(names,s,ratio,rotation,result);
    }
}
