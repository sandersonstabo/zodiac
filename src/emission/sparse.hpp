#pragma once

#include "marginal.hpp"

namespace emission {
constexpr std::array<unsigned,7> knots{0,1,2,4,6,7,8};
constexpr std::array<unsigned,7> weights{549,2048,2016,4004,2016,2048,549};
constexpr unsigned denominator=13230;

struct SettingIndex {
    unsigned model,node;
};

struct SparseGrid {
    std::vector<WheelTable> wheels;
    std::vector<SettingIndex> indices;
    std::vector<Spec> models;
    explicit SparseGrid(Factorization const& f,std::vector<Spec> candidates)
        : models(std::move(candidates)) {
        for (unsigned k=0;k<models.size();++k) {
            auto const& s=models[k];
            for (unsigned i=0;i<knots.size();++i) {
                if (k>0 && knots[i]==8) continue;
                wheels.emplace_back(f,s.capacity,s.error,knots[i]/8.);
                indices.push_back({k,i});
            }
        }
    }

    std::vector<std::array<Marginal,7>> collect(Factorization const& f) const {
        auto values=marginalize(f,wheels);
        std::vector<std::array<Marginal,7>> rows(models.size());
        for (size_t i=0;i<indices.size();++i)
            rows[indices[i].model][indices[i].node]=values[i];
        for (size_t k=1;k<models.size();++k) rows[k].back()=rows[0].back();
        return rows;
    }
};

inline Marginal average(std::array<Marginal,7> const& rows,bool endpoints) {
    Marginal output;
    for (unsigned i=0;i<rows.size();++i) {
        auto c=endpoints?.5*(i==0 || i==6):double(weights[i])/denominator;
        auto const& row=rows[i];
        output.mass+=c*row.mass;
        for (unsigned a=0;a<4;++a) for (unsigned b=0;b<4;++b) output.distance[a][b]+=c*row.distance[a][b];
        for (unsigned a=0;a<8;++a) for (unsigned b=0;b<26;++b) output.scores[a][b]+=c*row.scores[a][b];
        for (unsigned a=0;a<26;++a) for (unsigned b=0;b<26;++b) output.am[a][b]+=c*row.am[a][b];
    }
    return output;
}
}
