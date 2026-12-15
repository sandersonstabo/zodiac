#include "../../src/infill/optimum.hpp"
#include <cassert>
#include <set>
#include <sstream>

using namespace infill;

Cost literal(Weights const& model, std::string given, std::vector<int> const& steps, std::string const& word) {
    Cost result = 0;
    for (auto i : steps) {
        double total = 0, selected = 0;
        for (char symbol = 'A'; symbol <= 'Z'; ++symbol) {
            given[i] = symbol;
            double value = 1;
            for (int k = i; k < int(given.size()) && given[k] != '.' && k <= i+4; ++k) {
                int start = k;
                while (start > 0 && k-start < 4 && given[start-1] != '.') --start;
                unsigned j = 0;
                for (int t = start; t < k; ++t) j = 26*j + given[t]-'A'+1;
                value *= model[j][given[k]-'A'];
            }
            if (symbol == word[i]) selected = value;
            total += value;
        }
        result += std::llround(-std::log(selected/total)*scale);
        given[i] = word[i];
    }
    return result;
}

std::vector<Candidate> brute(Weights const& model, Task const& task) {
    std::set<Candidate> unique;
    for (auto const& row : task.rows) {
        auto word = task.visible;
        auto extend = [&](auto rec, unsigned step, bool hit) -> void {
            if (step == task.order.size()) {
                if (!task.require || hit) unique.insert({literal(model,task.visible,task.order,word),word});
                return;
            }
            int pos = task.order[step];
            for (char c = 'A'; c <= 'Z'; ++c) if (row[pos] & (1u << (c-'A'))) {
                word[pos] = c;
                rec(rec,step+1,hit || c == 'F' || c == 'M');
            }
        };
        extend(extend,0,false);
    }
    return {unique.begin(),unique.end()};
}

void check(Weights const& model, Task const& t) {
    Forecast f(model,1);
    auto exploratory = solve(f,t);
    auto reference = brute(model,t);
    if (t.truth != "-") {
        Cost loss = literal(model,t.visible,t.order,t.truth);
        assert(exploratory.truth == loss);
        auto less = std::ranges::count_if(reference,[&](auto const& c){ return c.loss < loss; });
        auto equal = std::ranges::count_if(reference,[&](auto const& c){ return c.loss == loss; });
        assert(exploratory.below == std::min<long>(32,less));
        assert(exploratory.equal == (less >= 32 ? 0 : std::min<long>(33-less,equal)));
    }
    if (reference.size() > 2) reference.resize(2);
    assert(exploratory.best.entries == reference);
}

int main() {
    Weights model(contexts);
    for (auto& data : model) data.fill(1.f/26);
    check(model,Task{"t",".ABCD.","AABCDF",false,{0,5},{Range(6,all)}});
    std::uint32_t seed = 125;
    for (auto& data : model) for (auto& x : data) {
        seed = seed*1664525u + 1013904223u;
        x = (1+(seed >> 20))/65536.f;
    }
    for (std::string visible : {".ABCD.","..A.BCDE.F...","A....DE...Z","...ABC..D..",
                                ".AB..ZABCD...","A..DE....K.","...C.D.E.F.GH."}) {
        Task t{"t",visible,"-",false,{},{}};
        for (unsigned pos = 0; pos < visible.size(); ++pos)
            if (visible[pos] == '.') t.order.push_back(pos);
        for (int run = 0; run < 3; ++run) {
            t.rows.clear();
            for (int n = 0; n < 2; ++n) {
                Range row(visible.size());
                for (auto pos : t.order)
                    row[pos] = (1u << ((pos*3+n+run)%26)) | (1u << (pos%2 ? 12 : 5));
                t.rows.push_back(row);
            }
            t.rows.push_back(t.rows[0]);
            for (auto required : {true,false}) {
                t.require = required;
                check(model,t);
            }
            std::rotate(t.order.begin(),t.order.begin()+1,t.order.end());
            if (run == 1) std::ranges::reverse(t.order);
        }
    }
    for (auto visible : {"..LIFE", ".ABCD.", ".ABCD.EFGH.", ".A.B.C"}) {
        std::string mask(visible);
        Task t{"t",mask,"-",false,{},{Range(mask.size(),all)}};
        for (unsigned p = 0; p < mask.size(); ++p) if (mask[p] == '.') t.order.push_back(p);
        auto answers = brute(model,t);
        for (int i : {0,1,15,31,32,37}) {
            t.truth = answers[i].word;
            check(model,t);
        }
    }
    std::istringstream line("A..C - 1 1 2 1 5 32");
    auto parsed = read(line,"case");
    check(model,parsed);
}
