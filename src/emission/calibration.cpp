#include "wheel.hpp"
#include <iomanip>
#include <iostream>

int main() {
    using namespace emission;
    std::cout<<"cipher\torder\tstart\tlength\tinformative\tcapacity\tbest_error\tlog_score\tuniform_log"
               "\tlow\thigh\n"<<std::setprecision(12);
    for (std::string code:{"z408","z340"}) {
        auto read=read_solution(code);
        auto f=read.window(0,read.size());
        auto m=inventory(code);
        auto examine=[&](std::string_view order,std::string const& s,unsigned first,unsigned n){
            auto raw=s.substr(first,n);
            auto text=Solution(code).decode(raw);
            auto model=profiles({{raw,text}},m);
            auto summary=fit(model);
            unsigned active=0;
            for (auto const& g:model) active+=(g.capacity>1)*g.length;
            std::cout<<code<<'\t'<<order<<'\t'<<first+1<<'\t'<<n<<'\t'<<active<<'\t'
                     <<std::accumulate(m.begin(),m.end(),0)<<'\t'<<summary.error<<'\t'<<summary.score<<'\t'
                     <<summary.scores.back()<<'\t'<<summary.lower/100.0<<'\t'<<summary.upper/100.0<<'\n';
        };
        examine("solved",f.cipher,0,read.size());
        if (code=="z408") {
            examine("segment",f.cipher,0,136);
            examine("segment",f.cipher,136,136);
            examine("segment",f.cipher,272,118);
            examine("first_two",f.cipher,0,272);
        } else {
            examine("printed",read_pattern(code).symbols,0,340);
            examine("segment",f.cipher,0,153);
            examine("segment",f.cipher,153,153);
            examine("segment",f.cipher,306,34);
        }
    }
}
