#include "boundary.hpp"
#include "coordinate.hpp"
#include "merge.hpp"
#include <iomanip>
#include <iostream>

using namespace emission;

constexpr unsigned square=26*26,cube=square*26,features=cube+2*square;
using Cells=std::array<double,features>;

void accumulate(Cells& table,Shared const& key,double p) {
    auto [h,a,m,e,z]=key;
    table[(h*26+a)*26+m]+=p;
    table[cube+a*26+m]+=p;
    table[cube+square+e*26+z]+=p;
}

struct Block {
    double y{},positive{},mass{},joint{},ran{},ig{},ly{},ing{},lly{};
    Cells scores{};

    void add(Shared const& key,unsigned gap,double p) {
        mass+=p;
        accumulate(scores,key,p);
        auto [h,a,m,e,z]=key;
        if (h=='R'-'A' && a==0 && m=='N'-'A') ran+=p;
        if (e=='I'-'A' && z=='G'-'A') {
            ig+=p;
            if (gap=='N'-'A') ing+=p;
        }
        if (e=='L'-'A' && z=='Y'-'A') {
            ly+=p;
            if (gap=='L'-'A') lly+=p;
        }
    }
};

void statistics(std::ostream& out,Spec const& spec,std::vector<Block> const& data,Cells const& prior) {
    std::array<double,2> total{};
    unsigned groups=data.size();
    for (unsigned j=0;j<groups;++j) total[j>=groups/2]+=data[j].joint;
    double normalizer=total[0]+total[1];
    for (unsigned i=0;i<features;++i) {
        if (prior[i]==0) continue;
        unsigned digits=i<cube?3:2;
        std::string label(digits,'A');
        auto number=i<cube?i:i%square;
        for (unsigned j=digits;j--;) {
            label[j]+=number%26;
            number/=26;
        }
        std::array<double,2> sums{};
        unsigned hits=0;
        for (unsigned j=0;j<groups;++j) {
            auto const& v=data[j];
            sums[j>=groups/2]+=v.scores[i]/v.mass*v.joint;
            hits+=v.scores[i]>0;
        }
        double posterior=(sums[0]+sums[1])/normalizer,ss=0;
        for (auto const& v:data) {
            double residual=(v.scores[i]/v.mass-posterior)*v.joint;
            ss+=residual*residual;
        }
        out<<spec.code<<'\t'<<spec.error<<'\t'<<(i<cube?"early":i<cube+square?"suffix":"late")<<'\t'
           <<label<<'\t'<<prior[i]<<'\t'<<posterior<<'\t'<<std::sqrt(ss*groups/(groups-1))/normalizer
           <<'\t'<<sums[0]/total[0]<<'\t'<<sums[1]/total[1]<<'\t'<<hits<<'\n';
    }
    out.flush();
}

int main(int argc,char** argv) {
    if (argc!=9) throw std::invalid_argument("Expected corpus span context particles terminal groups seed detail");
    int span=std::stoi(argv[2]),n=std::stoi(argv[4]),draws=std::stoi(argv[5]),groups=std::stoi(argv[6]);
    std::string context=argv[3];
    if (context!="reset" && !(context=="after" && span==5)) throw std::invalid_argument("Invalid context");
    if (n<1 || draws<0 || draws>n || groups<4 || groups%2) throw std::invalid_argument("Invalid sample sizes");
    std::mt19937_64 stream(std::stoull(argv[7]));
    auto p=linkage::model("build/inputs",argv[1],span);
    auto tensor=context=="reset"?LetterTensor(p):LetterTensor(Training("build/inputs",argv[1]).fitted(true));
    auto prior=tensor.table();
    auto px=std::accumulate(prior.begin(),prior.end(),0.);
    Cells distribution{};
    unsigned available=0;
    for (unsigned j=0;j<prior.size();++j) if (prior[j]>0) {
        ++available;
        accumulate(distribution,decode(26,j),prior[j]/px);
    }
    std::cerr<<std::setprecision(16)<<"groups "<<available<<" mass "<<px<<'\n';
    Observation y(read_pattern("z32").symbols,"");
    std::cout<<"capacity\terror\tblock\tx\ty\tpositive\tjoint\tmissed\tran\tig\ting\tly\tlly\n"
             <<std::setprecision(15);
    std::ofstream out(argv[8]);
    out.exceptions(std::ios::badbit|std::ios::failbit);
    out<<"capacity\terror\tfeature\tvalue\tprior\tposterior\tse\tfirst\tsecond\thits\n"<<std::setprecision(13);
    for (auto const& spec:comparison()) {
        if (spec.code=="z408" && spec.method==Operation::page) continue;
        Kernel k(p,spec.capacity);
        Coordinate conditioned(26,spec.capacity,prior);
        auto m=std::accumulate(spec.capacity.begin(),spec.capacity.end(),0u);
        double positive=permutations(m,5),correction=permutations(m-5,3)/permutations(m-29,3);
        std::vector<uint64_t> seeds(groups);
        for (auto& s:seeds) s=stream();
        std::vector<Block> data(groups);
        #pragma omp parallel
        {
            Population<Tagged> particles(n);
            Filter base(k,n);
            #pragma omp for schedule(dynamic,1) ordered
            for (int g=0;g<groups;++g) {
                std::mt19937_64 random(seeds[g]);
                auto& row=data[g];
                Wheels w(spec.error);
                row.y=std::exp(base.run(w,y,random()).first);
                Terminal term(tensor,prior,draws,random());
                row.positive=positive*conditioned.run(k,particles,w,y,random(),[&](Tagged const& s,double prob) {
                    term.observe(s,w,prob,[&](Shared const& signs,double value) {
                        row.add(signs,s.key[y.path[27].id]/width,value);
                    });
                });
                term.verify();
                if (!(row.mass>0)) throw std::runtime_error("No feasible completions");
                row.joint=row.positive*correction*row.mass;
                #pragma omp ordered
                {
                    std::cout<<spec.code<<'\t'<<spec.error<<'\t'<<g<<'\t'<<px<<'\t'<<row.y<<'\t'<<row.positive
                             <<'\t'<<row.joint<<'\t'<<row.mass;
                    for (auto weight:{row.ran,row.ig,row.ing,row.ly,row.lly}) std::cout<<'\t'<<weight/row.mass;
                    std::cout<<'\n';
                    if (g%16==15 || g+1==groups) std::cout.flush();
                }
            }
        }
        statistics(out,spec,data,distribution);
    }
}
