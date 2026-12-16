#include "boundary.hpp"
#include "merge.hpp"
#include "coarsening.hpp"
#include <iomanip>
#include <iostream>

using namespace emission;

struct Trial {
    double joint{},y{},front{},effective{},ran{};
    Gap gap;
    std::vector<double> share;
};

int main(int argc,char** argv) {
    if (argc!=8 && argc!=9) throw std::invalid_argument("Expected reference span context particles groups seed output [scope]");
    int span=std::stoi(argv[2]),n=std::stoi(argv[4]),groups=std::stoi(argv[5]);
    std::string context=argv[3];
    if (context!="reset" && !(context=="after" && span==5)) throw std::invalid_argument("Invalid context");
    if (n<1 || groups<4 || groups%2) throw std::invalid_argument("Invalid sample sizes");
    std::mt19937_64 stream(std::stoull(argv[6]));
    auto model=linkage::model("build/inputs",argv[1],span);
    auto choices=context=="reset"?singleRepairs(model):singleRepairs(Training("build/inputs",argv[1]).fitted(true));
    auto mode=scope(argc==8?"full":argv[8]);
    Coarsening obs(choices,mode);
    auto pair=examples("target",1).front();
    Observation y(pair.y,"");
    std::ofstream out(argv[7]);
    out.exceptions(std::ios::badbit|std::ios::failbit);
    out<<"capacity\terror\ttext\tlinks\tprior\tposterior\tse\tfirst\tsecond\thits\tlargest\n"<<std::setprecision(13);
    std::cout<<"capacity\terror\tgroup\tclass_mass\tfront_prior\ty\tjoint\tfront\tess";
    if (mode!=Scope::full) std::cout<<"\tran";
    if (mode==Scope::both) {
        std::cout<<"\tcorrected";
        for (auto prefix:{"IG_","LY_"}) for (char a='A';a<='Z';++a) std::cout<<'\t'<<prefix<<a;
    }
    std::cout<<'\n'<<std::setprecision(15);
    double front=0;
    for (auto const& c:choices) if (c.text[3]!='N') front+=c.prior;
    for (auto const& spec:comparison()) {
        if (spec.code=="z408" && spec.method==Operation::page) continue;
        Kernel kernel(model,spec.capacity);
        Stencil stencil(spec.capacity,obs.choices,obs.positions,obs.reserved);
        auto size=std::accumulate(spec.capacity.begin(),spec.capacity.end(),0u);
        double correction=permutations(size-5,3)/permutations(size-29,3);
        double adjustment=mode==Scope::full?permutations(size,8)/permutations(size-29,3):permutations(size,stencil.links);
        std::vector<uint64_t> seeds(groups);
        for (auto& s:seeds) s=stream();
        std::vector<Trial> data(groups);
        #pragma omp parallel
        {
            Population<Tagged> sample(n);
            Filter base(kernel,n);
            #pragma omp for schedule(dynamic,1) ordered
            for (int g=0;g<groups;++g) {
                Wheels w(spec.error);
                auto& r=data[g];
                r.share.resize(obs.choices.size());
                std::mt19937_64 random(seeds[g]);
                r.y=std::exp(base.run(w,y,random()).first);
                auto joint=stencil.run(kernel,sample,w,y,random(),[&](unsigned j,double p,Tagged const& s) {
                    r.share[j]+=p;
                    r.front+=p*obs.proportions[j].front;
                    r.ran+=p*obs.proportions[j].ran;
                    if (mode==Scope::both) {
                        auto letter=s.key[y.path[27].id]/width;
                        r.gap.observe(obs.choices[j].text,letter,p*correction*remaining(s,w,"MOT"));
                    }
                });
                r.joint=std::exp(joint.first)*stencil.scale()*adjustment;
                r.effective=joint.minEss;
                #pragma omp ordered
                {
                    std::cout<<spec.code<<'\t'<<spec.error<<'\t'<<g<<'\t'<<stencil.prior<<'\t'<<front/stencil.prior
                             <<'\t'<<r.y<<'\t'<<r.joint<<'\t'<<r.front<<'\t'<<r.effective;
                    if (mode!=Scope::full) std::cout<<'\t'<<r.ran;
                    if (mode==Scope::both) {
                        std::cout<<'\t'<<r.gap.corrected;
                        for (auto const& h:r.gap.mass) for (auto v:h) std::cout<<'\t'<<v;
                    }
                    std::cout<<'\n';
                    if (g%16==15 || g+1==groups) std::cout.flush();
                }
            }
        }
        std::array<double,2> total{};
        for (int g=0;g<groups;++g) total[g>=groups/2]+=data[g].joint;
        double all=total[0]+total[1];
        for (unsigned j=0;j<choices.size();++j) {
            unsigned hits=0;
            std::array<double,2> part{};
            double largest=0;
            for (int g=0;g<groups;++g) {
                auto const& r=data[g];
                double mass=r.share[obs.group[j]]*obs.inside[j]*r.joint;
                part[g>=groups/2]+=mass;
                largest=std::max(largest,mass);
                hits+=mass>0;
            }
            double sum=part[0]+part[1];
            double posterior=sum/all,residual=0;
            for (auto const& r:data) {
                double error=(r.share[obs.group[j]]*obs.inside[j]-posterior)*r.joint;
                residual+=error*error;
            }
            auto const& c=choices[j];
            out<<spec.code<<'\t'<<spec.error<<'\t'<<c.text<<'\t'<<c.linked<<'\t'<<c.prior/stencil.prior<<'\t'
               <<posterior<<'\t'<<std::sqrt(residual*groups/(groups-1))/all<<'\t'
               <<part[0]/total[0]<<'\t'<<part[1]/total[1]<<'\t'<<hits<<'\t'<<(sum>0?largest/sum:0)<<'\n';
        }
        out.flush();
    }
}
