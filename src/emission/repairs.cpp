#include "boundary.hpp"
#include "merge.hpp"
#include "stencil.hpp"
#include <iomanip>
#include <iostream>

using namespace emission;

struct Trial {
    double joint{},y{},front{},effective{};
    std::vector<double> share;
};

int main(int argc,char** argv) {
    if (argc!=8) throw std::invalid_argument("Expected reference span context particles groups seed output");
    int span=std::stoi(argv[2]),n=std::stoi(argv[4]),groups=std::stoi(argv[5]);
    std::string context=argv[3];
    if (context!="reset" && !(context=="after" && span==5)) throw std::invalid_argument("Invalid context");
    if (n<1 || groups<4 || groups%2) throw std::invalid_argument("Invalid sample sizes");
    std::mt19937_64 stream(std::stoull(argv[6]));
    auto model=linkage::model("build/inputs",argv[1],span);
    auto choices=context=="reset"?singleRepairs(model):singleRepairs(Training("build/inputs",argv[1]).fitted(true));
    auto pair=examples("target",1).front();
    Observation y(pair.y,"");
    std::ofstream out(argv[7]);
    out.exceptions(std::ios::badbit|std::ios::failbit);
    out<<"capacity\terror\ttext\tlinks\tprior\tposterior\tse\tfirst\tsecond\thits\tlargest\n"<<std::setprecision(13);
    std::cout<<"capacity\terror\tgroup\tclass_mass\tfront_prior\ty\tjoint\tfront\tess\n"<<std::setprecision(15);
    double front=0;
    for (auto const& c:choices) if (c.text[3]!='N') front+=c.prior;
    for (auto const& spec:comparison()) {
        if (spec.code=="z408" && spec.method==Operation::page) continue;
        Kernel kernel(model,spec.capacity);
        Stencil stencil(spec.capacity,choices,{7,8,9,26,28},"MOT");
        auto size=std::accumulate(spec.capacity.begin(),spec.capacity.end(),0u);
        double adjustment=permutations(size,8)/permutations(size-29,3);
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
                r.share.resize(choices.size());
                std::mt19937_64 random(seeds[g]);
                r.y=std::exp(base.run(w,y,random()).first);
                auto joint=stencil.run(kernel,sample,w,y,random(),[&](unsigned j,double p) {
                    r.share[j]+=p;
                    if (choices[j].text[3]!='N') r.front+=p;
                });
                r.joint=std::exp(joint.first)*stencil.scale()*adjustment;
                r.effective=joint.minEss;
                #pragma omp ordered
                {
                    std::cout<<spec.code<<'\t'<<spec.error<<'\t'<<g<<'\t'<<stencil.prior<<'\t'<<front/stencil.prior
                             <<'\t'<<r.y<<'\t'<<r.joint<<'\t'<<r.front<<'\t'<<r.effective<<'\n';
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
                double mass=r.share[j]*r.joint;
                part[g>=groups/2]+=mass;
                largest=std::max(largest,mass);
                hits+=mass>0;
            }
            double sum=part[0]+part[1];
            double posterior=sum/all,residual=0;
            for (auto const& r:data) {
                double error=(r.share[j]-posterior)*r.joint;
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
