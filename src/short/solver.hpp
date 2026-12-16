#pragma once

#include "index.hpp"

namespace shortwords {
using spacing::Counts;

struct Cache {
    struct Saved {
        Domain row{};
        unsigned key = UINT32_MAX;
        Stats value;
    };
    std::vector<Saved> storage;
    Domain include{};
    unsigned mask = 0;

    explicit Cache(Tile const& t) {
        for (unsigned j = 0; j < 4; ++j)
            include[j] = (t.variable&(1u<<j)) ? alphabet : 0;
        auto load = t.members.size()/t.dimensions;
        if (load < 8) return;
        auto capacity = load < 32 ? 256u : load < 150 ? 1024u : 4096u;
        if (!t.variable) capacity = std::min(capacity,std::bit_ceil(t.dimensions));
        storage.resize(capacity);
        mask = capacity-1;
    }

    Stats lookup(Tile const& tile, unsigned code, Domain const& row) {
        if (storage.empty()) return tile.score(code,row);
        Domain used;
        unsigned hash = code;
        for (unsigned j = 0; j < 4; ++j) {
            used[j] = row[j]&include[j];
            hash = hash*2654435761u+used[j];
        }
        hash ^= hash>>16;
        hash *= 2246822519u;
        auto& index = storage[(hash>>10)&mask];
        if (index.key != code || index.row != used)
            index = {used,code,tile.score(code,row)};
        return index.value;
    }
};

struct Sheet {
    Counts mass, best;

    void reset() {
        mass.literal = 0;
        mass.error = 0;
        best.literal = 0;
        best.error = 0;
    }

    void extend(Stats const& f, Number const& scale, Sheet const& after, Number& scratch) {
        if (f.equal) {
            scratch = scale*f.equal;
            mpz_addmul(mass.literal.get_mpz_t(),scratch.get_mpz_t(),after.mass.literal.get_mpz_t());
            mpz_addmul(mass.error.get_mpz_t(),scratch.get_mpz_t(),after.mass.error.get_mpz_t());
            scratch = scale*f.best*after.best.literal;
            if (best.literal < scratch) best.literal = scratch;
            if (after.best.error != 0) {
                scratch = scale*f.best*after.best.error;
                if (best.error < scratch) best.error = scratch;
            }
        }
        if (f.changed) {
            scratch = scale*f.changed;
            mpz_addmul(mass.error.get_mpz_t(),scratch.get_mpz_t(),after.mass.literal.get_mpz_t());
            scratch = scale*f.other*after.best.literal;
            if (best.error < scratch) best.error = scratch;
        }
    }
};

struct Solver {
    Lexicon const& lex;
    std::vector<Cache> banks;
    std::array<Number,14> powers{};
    std::array<Sheet,14> data{};
    std::array<Stats,2*locations> freqs{};
    std::array<unsigned,2*locations> keys{};
    Number scratch;

    Solver(Lexicon const& index, Weight scale) : lex(index) {
        for (auto const& entry : lex.entries) banks.emplace_back(entry);
        powers[1] = 1;
        for (unsigned i = 2; i <= 13; ++i) powers[i] = powers[i-1]*scale;
        data[13].mass.literal = 1;
        data[13].best.literal = 1;
    }

    void start(Values const& v) {
        for (size_t j = 0; j < lex.entries.size(); ++j) keys[j] = lex.entries[j].code(v);
    }

    void fill(Domain const& row) {
        for (size_t j = 0; j < lex.entries.size(); ++j)
            freqs[j] = banks[j].lookup(lex.entries[j],keys[j],row);
    }

    Sheet const& run(Domain const& row, bool whole) {
        auto const& table = whole ? lex.whole : lex.clipped;
        for (unsigned i = 13; i-- > 0;) {
            auto& cell = data[i];
            cell.reset();
            for (unsigned j = i+1; j <= 13; ++j)
                cell.extend(freqs[table[slot(i,j)]],powers[j-i],data[j],scratch);
        }
        unsigned unseen = 0;
        for (unsigned j = 0; j < 4; ++j) unseen += std::popcount(row[j])-1;
        mpz_addmul_ui(data[0].mass.error.get_mpz_t(),data[0].mass.literal.get_mpz_t(),unseen);
        return data[0];
    }
};

struct Winner {
    Mask row{};
    Number score;
    uint64_t ties = 0;

    void insert(Mask const& box, Number const& value, uint64_t count) {
        if (value < score) return;
        if (value > score || !ties) {
            row = box;
            score = value;
            ties = count;
        } else {
            row = std::min(row,box);
            ties += count;
        }
    }
};

struct Category {
    Counts mass;
    std::array<Winner,2> winner;

    void add(Sheet const& result, Mask const& row) {
        mass.add(result.mass);
        winner[0].insert(row,result.best.literal,1);
        winner[1].insert(row,result.best.error,1);
    }

    void combine(Category const& extra) {
        mass.add(extra.mass);
        for (unsigned i = 0; i < 2; ++i) {
            auto const& w = extra.winner[i];
            if (w.ties) winner[i].insert(w.row,w.score,w.ties);
        }
    }

    Winner const& best(bool noisy) const {
        return noisy && winner[1].score > winner[0].score*325 ? winner[1] : winner[0];
    }
};

struct Group {
    uint64_t volume = 0, rows = 0;
    std::array<Category,2> modes;

    void combine(Group const& extra) {
        rows += extra.rows;
        volume += extra.volume;
        for (unsigned b = 0; b < 2; ++b) modes[b].combine(extra.modes[b]);
    }
};
}
