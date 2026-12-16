#include "selection.hpp"
#include "boundary.hpp"
#include "merge.hpp"
#include <iomanip>
#include <iostream>

using namespace emission;

struct List {
    double total{};
    std::vector<std::string> top,openings{"OFTHE","ONTHE","INTHE"};

    List(char const* leaders,char const* prefixes) {
        std::ifstream table(leaders),starts(prefixes);
        std::string h,text;
        std::getline(table,h);
        if (h!="rank\ttext\tmass\tprobability\tcumulative") throw std::invalid_argument("Invalid leader header");
        double mass,p,sum,last=0;
        unsigned j;
        while (table>>j>>text>>mass>>p>>sum) {
            if (top.empty()) total=mass/p;
            if (j!=top.size()+1 || !(p>0 && mass>0) || std::abs(mass/(total*p)-1)>1.e-10 ||
                std::abs(last+p-sum)>1.e-10) throw std::invalid_argument("Invalid ranked mass");
            top.push_back(text);
            last=sum;
        }
        if (!table.eof() || top.size()!=32768) throw std::invalid_argument("Incomplete leader list");
        std::getline(starts,h);
        if (h!="prefix\trank\tprobability") throw std::invalid_argument("Invalid opening header");
        for (unsigned i=1;i<=3;++i) {
            if (!(starts>>text>>j>>p) || j!=i) throw std::invalid_argument("Invalid opening table");
            openings.push_back(text);
        }
    }
};

struct Group {
    double y{},scale{};
    std::vector<double> scores;
};

void statistics(std::ostream& out,Spec const& spec,selection::Domain const& d,
                std::vector<Group> const& groups,double total) {
    unsigned n=groups.size();
    std::array<double,2> denominator{};
    for (unsigned j=0;j<n;++j) denominator[j>=n/2]+=groups[j].y;
    double y=denominator[0]+denominator[1];
    double scale=d.prior[0]/total;
    for (unsigned i=0;i<d.rows.size();++i) {
        auto const& r=d.rows[i];
        std::array<double,2> sums{};
        unsigned hits=0;
        double biggest=0;
        for (unsigned j=0;j<n;++j) {
            double term=groups[j].scale*groups[j].scores[i]*scale;
            sums[j>=n/2]+=term;
            hits+=term>0;
            biggest=std::max(biggest,term);
        }
        auto combined=sums[0]+sums[1],estimate=combined/y;
        double ss=0;
        for (auto const& g:groups) {
            auto residual=g.scale*g.scores[i]*scale-estimate*g.y;
            ss+=residual*residual;
        }
        out<<spec.code<<'\t'<<spec.error<<'\t'<<r.text<<'\t'<<r.rank<<'\t'<<r.mass/total<<'\t'<<estimate
           <<'\t'<<std::sqrt(ss*n/(n-1))/y<<'\t'<<sums[0]/denominator[0]<<'\t'<<sums[1]/denominator[1]
           <<'\t'<<hits<<'\t'<<(combined>0?biggest/combined:0)<<'\n';
    }
    out.flush();
}

int main(int argc,char** argv) {
    if (argc!=10)
        throw std::invalid_argument("Expected corpus span context particles groups seed leaders prefixes detail");
    std::string context=argv[3];
    unsigned span=std::stoul(argv[2]),n=std::stoul(argv[4]),groups=std::stoul(argv[5]);
    if (context!="reset" && !(context=="after" && span==5)) throw std::invalid_argument("Invalid context");
    if (!n || groups<4 || groups%2) throw std::invalid_argument("Invalid group or particle count");
    List list(argv[7],argv[8]);
    auto p=linkage::model("build/inputs",argv[1],span);
    auto domain=context=="reset"?selection::Domain(p,list.top,list.openings):
        selection::Domain(Training("build/inputs",argv[1]).fitted(true),list.top,list.openings);
    std::cerr<<"choices "<<domain.rows.size()<<" groups "<<domain.members.size()<<'\n';
    std::ofstream detail(argv[9]);
    detail.exceptions(std::ios::badbit|std::ios::failbit);
    detail<<"capacity\terror\ttext\trank\tprior\tscaled\tse\tfirst\tsecond\thits\tlargest\n"<<std::setprecision(14);
    std::cout<<"capacity\terror\tblock\tset\tcount\tprior\ty\tjoint\n"<<std::setprecision(15);
    std::mt19937_64 random(std::stoull(argv[6]));
    Observation y(read_pattern("z32").symbols,"");
    for (auto const& spec:comparison()) {
        if (spec.code=="z408" && spec.method==Operation::page) continue;
        Kernel k(p,spec.capacity);
        Coordinate tree(26,spec.capacity,domain.weights);
        auto m=std::accumulate(spec.capacity.begin(),spec.capacity.end(),0u);
        auto factor=permutations(m,8)/permutations(m-29,3);
        std::vector<Group> results(groups);
        std::vector<uint64_t> seeds(groups);
        for (auto& seed:seeds) seed=random();
        #pragma omp parallel
        {
            Population<Tagged> particles(n);
            Filter alone(k,n);
            #pragma omp for schedule(dynamic,1) ordered
            for (unsigned j=0;j<groups;++j) {
                auto& row=results[j];
                std::mt19937_64 stream(seeds[j]);
                Wheels wheels(spec.error);
                row.y=std::exp(alone.run(wheels,y,stream()).first);
                row.scores.resize(domain.rows.size());
                row.scale=factor*tree.run(k,particles,wheels,y,stream(),[&](Tagged const& s,double a){
                    domain.accumulate(s.branch,freeSlots(s,wheels,26),a,row.scores);
                });
                auto sums=domain.classify(row.scores);
                if (!(sums.front()>0 && sums.front()<1.000000001))
                    throw std::logic_error("Availability correction out of bounds");
                #pragma omp ordered
                {
                    for (unsigned i=0;i<domain.classes.size();++i)
                        std::cout<<spec.code<<'\t'<<spec.error<<'\t'<<j<<'\t'<<domain.classes[i]<<'\t'
                            <<domain.counts[i]<<'\t'<<domain.prior[i]/list.total<<'\t'<<row.y<<'\t'
                            <<row.scale*sums[i]*domain.prior[0]/domain.prior[i]<<'\n';
                    if (j%16==15) std::cout.flush();
                }
            }
        }
        statistics(detail,spec,domain,results,list.total);
    }
}
