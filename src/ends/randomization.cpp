#include "placement.hpp"

#include <iostream>
#include <map>

namespace ends {

using Group = std::array<int,6>;
using Histogram = std::map<Group, std::array<std::uint64_t,2>>;

struct Census {
    const Input& target;
    const Lookup& lookup;
    const Order& order;
    Histogram& output;
    std::vector<Candidate> options;
    Input x{};
    Order remaining = counts;

    void visit(int i, int used) {
        if (i == 13) {
            auto result = lookup.evaluate(x,options);
            bool special = true, triple = true, classes = true;
            int a = 0, b = 0;
            for (int j = 0; j < 13; ++j) {
                auto s = x[j];
                if (s == hook || s == cross) special &= target[j] == s;
                if (s == 7) triple &= target[j] == s;
                classes &= counts[s] == counts[target[j]];
                if (s == hook) a = (j+26-lookup.hook_index)%13;
                if (s == cross) b = (j+26-lookup.cross_index)%13;
            }
            auto tally = [&](const Result& r, int width) {
                auto& row = output[{width,special,triple,classes,a==b,r.total}];
                row[0] += 12;
                row[1] += r.possible;
            };
            tally(result.unrestricted,0);
            tally(result.narrow,1);
            return;
        }
        for (int k = 0; k < std::min(used+1,8); ++k) {
            Sign s = order[k];
            if (remaining[s] == 0) continue;
            x[i] = s;
            --remaining[s];
            visit(i+1,used+(k==used));
            ++remaining[s];
        }
    }
};

inline std::vector<Order> canonical() {
    std::vector<Order> out;
    std::array<int,8> sequence{};
    std::iota(sequence.begin(),sequence.end(),0);
    do {
        Order inv{};
        for (int i = 0; i < 8; ++i) inv[sequence[i]] = i;
        if (inv[0] < inv[1] && inv[1] < inv[2] && inv[3] < inv[4]) {
            Order order{};
            std::ranges::copy(sequence,order.begin());
            out.push_back(order);
        }
    } while (std::next_permutation(sequence.begin(),sequence.end()));
    return out;
}

Histogram shuffled(const Input& target, const Lookup& lookup) {
    auto orders = canonical();
    Histogram merged;
    #pragma omp parallel
    {
        Histogram local;
        #pragma omp for schedule(dynamic,4)
        for (std::size_t i = 0; i < orders.size(); ++i) {
            auto const& order = orders[i];
            Census run{target,lookup,order,local,lookup.select(order)};
            run.visit(0,0);
        }
        #pragma omp critical
        for (auto const& [group,amount] : local) {
            auto& cell = merged[group];
            cell[0] += amount[0];
            cell[1] += amount[1];
        }
    }
    return merged;
}

void print_groups(const Input& target, const Lookup& lookup) {
    std::cout << "width\tspecial\ttriple\tclasses\tcoincide\tsurvive\tinputs\tactual\n";
    auto rows = shuffled(target,lookup);
    std::array<std::uint64_t,2> totals{};
    for (auto const& [group,weights] : rows) {
        if (weights[1] > weights[0]) throw std::logic_error("Relabeling overflow");
        totals[group[0]] += weights[0];
        for (auto p : group) std::cout << p << '\t';
        std::cout << weights[0] << '\t' << weights[1] << '\n';
    }
    if (totals[0] != 129729600 || totals[0] != totals[1]) throw std::logic_error("Incomplete partition");
}

void vary_board(const Board& board, const Input& target) {
    std::cout << "hook\tcross\tobserved\tcount\tactual\tnarrow\tactual_narrow\n";
    for (int a : board.others) for (int b : board.others) if (a != b) {
        auto r = Lookup(board,a,b).score(target);
        std::cout << a+1 << '\t' << b+1 << '\t' << (a==board.left && b==board.right) << '\t'
                  << r.unrestricted.total << '\t' << r.unrestricted.actual << '\t'
                  << r.narrow.total << '\t' << r.narrow.actual << '\n';
    }
}

void fragments(const Lookup& lookup) {
    std::cout << "source\tstart\ttext\tpattern\thook\tcross\tcount\tnarrow\n";
    for (std::string name : {"z408","z340"}) {
        std::ifstream in("data/solutions/"+name+".txt");
        std::string text;
        for (char c; in.get(c);) if (uppercase(c)) text += c;
        if (text.size() != (name=="z408" ? 408 : 340)) throw std::invalid_argument("Unexpected plaintext size");
        if (name=="z408") text.resize(390);
        for (std::size_t start = 0; start+13 <= text.size(); ++start) {
            auto part = text.substr(start,13);
            std::array<std::string,4> inventory;
            auto distinct = Pattern(part).distinct;
            for (char c : distinct) {
                auto n = std::ranges::count(part,c);
                if (n <= 3) inventory[n] += c;
            }
            if (inventory[1].size()!=4 || inventory[2].size()!=3 || inventory[3].size()!=1) continue;
            for (char h : inventory[1]) for (char z : inventory[1]) if (h != z) {
                auto singles = inventory[1];
                std::erase(singles,h);
                std::erase(singles,z);
                auto symbols = inventory[2] + singles + h + z + inventory[3];
                auto pattern = part;
                for (auto& c : pattern) c = names[symbols.find(c)];
                auto r = lookup.score(encode(pattern));
                std::cout << name << '\t' << start+1 << '\t' << part << '\t' << pattern << '\t'
                          << h << '\t' << z << '\t' << r.unrestricted.total << '\t' << r.narrow.total << '\n';
            }
        }
    }
}

}

int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("Expected shuffled, marks or fragments");
    std::string_view mode = argv[1];
    auto x = ends::encode(read_pattern("z13").symbols);
    ends::Board board(read_pattern("z32").symbols);
    ends::Lookup lookup(board,board.left,board.right);
    if (mode == "shuffled") ends::print_groups(x,lookup);
    else if (mode == "marks") ends::vary_board(board,x);
    else if (mode == "fragments") ends::fragments(lookup);
    else throw std::invalid_argument("Unknown experiment");
}
