// Search or replay one exact dyadic cover of a four-dimensional phase sphere.
// stdin: cap count, then a b c d height_numerator height_denominator per row.
// Each of the eight face trees is preorder. 0 means eight children in lexicographic
// corner order; 1+i is a leaf using published cap i. Integers use unsigned LEB128.
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>

using boost::multiprecision::cpp_int;
using Point = std::array<int64_t, 4>;

struct Cap {
    Point normal;
    cpp_int numerator, denominator;
    std::array<double, 4> direction;
    double cosine;

    // Only this predicate can certify a vertex; use no floating point here.
    bool contains(const Point& ray) const {
        cpp_int dot = 0, squared = 0;
        for (int k = 0; k != 4; ++k) {
            dot += cpp_int(normal[k]) * ray[k];
            squared += cpp_int(ray[k]) * ray[k];
        }
        dot *= denominator;
        return dot >= 0 && dot * dot >= numerator * numerator * squared;
    }
};

struct Cube {
    int axis, sign, depth;
    std::array<int64_t, 3> ix;
    Point center() const {
        const int64_t den = int64_t(1) << depth;
        Point center;
        for (int k = 0, j = 0; k < 4; ++k) {
            center[k] = (k == axis) ? sign * den : 2 * ix[j++] + 1 - den;
        }
        return center;
    }
    Point vertex(int bits) const {
        Point v = center();
        for (int k = 0, shift = 2; k != 4; ++k) {
            if (k != axis) v[k] += ((bits >> shift--) & 1) ? 1 : -1;
        }
        return v;
    }
    Cube child(int bits) const {
        auto sub = *this;
        ++sub.depth;
        for (int j = 0; j != 3; ++j) sub.ix[j] = 2 * ix[j] + ((bits >> (2 - j)) & 1);
        return sub;
    }
};

static void write_code(std::ostream& out, unsigned n) {
    while (n >= 128) { out.put(static_cast<char>((n & 127) | 128)); n >>= 7; }
    out.put(static_cast<char>(n));
}
static unsigned read_code(std::istream& in) {
    unsigned n = 0;
    for (int shift = 0; shift <= 21; shift += 7) {
        int c = in.get();
        if (c == EOF) throw std::runtime_error("truncated cap tree");
        n |= unsigned(c & 127) << shift;
        if (c < 128) return n;
    }
    throw std::runtime_error("invalid leaf index encoding");
}

class Cover {
    const std::vector<Cap>& caps;
    std::fstream& stream;
    const bool replay;
    const unsigned long long max_nodes;
    const int max_depth;
    bool certified(const Cap& cap, const Cube& cube) const {
        for (int i = 0; i != 8; ++i) if (!cap.contains(cube.vertex(i))) return false;
        return true;
    }
public:
    unsigned long long nodes = 0, leaves = 0;
    int depth = 0;
    Cover(const std::vector<Cap>& caps, std::fstream& stream, bool replay,
          unsigned long long max_nodes, int max_depth)
        : caps(caps), stream(stream), replay(replay), max_nodes(max_nodes), max_depth(max_depth) {}

    void visit(const Cube& cube, const std::vector<unsigned>& candidates) {
        if (++nodes > max_nodes) throw std::runtime_error("node budget exhausted");
        depth = std::max(depth, cube.depth);
        std::vector<unsigned> retained;
        unsigned code = 0;
        if (replay) {
            code = read_code(stream);
            if (code && (code > caps.size() || !certified(caps[code-1], cube)))
                throw std::runtime_error("cap misses a vertex or index out of bounds");
        } else {
            const auto ctr = cube.center();
            double len = 0;
            for (auto y : ctr) len += double(y) * double(y);
            len = std::sqrt(len);
            for (auto i : candidates) {
                const auto& c = caps[i];
                const double dot = std::inner_product(c.direction.begin(), c.direction.end(),
                                                      ctr.begin(), 0.0);
                const double slack = dot - c.cosine * len;
                // Pruning is a search heuristic. Replay visits every named leaf, without pruning.
                if (slack < -std::sqrt(3.0) * (1.0 + c.cosine) - 1e-12 * len) continue;
                retained.push_back(i);
                if (slack >= -1e-12 * len && certified(c, cube)) { code = 1 + i; break; }
            }
            write_code(stream, code);
        }
        if (code) { ++leaves; return; }
        if (cube.depth >= max_depth) throw std::runtime_error("depth budget exhausted");
        for (int i = 0; i != 8; ++i) visit(cube.child(i), retained);
    }
};

int main(int argc, char** argv) {
    if (argc != 5) { std::cerr << "usage: cap_tree search|verify output max_depth max_nodes\n"; return 2; }
    try {
        const bool replay = std::string(argv[1]) == "verify";
        if (!replay && std::string(argv[1]) != "search") throw std::runtime_error("unknown mode");
        const int max_depth = std::stoi(argv[3]);
        if (max_depth < 0 || max_depth > 48) throw std::runtime_error("invalid depth");
        unsigned n;
        if (!(std::cin >> n) || n == 0 || n > 1000000) throw std::runtime_error("invalid cap count");
        std::vector<Cap> caps(n);
        for (auto& c : caps) {
            double norm = 0;
            for (auto& x : c.normal) { std::cin >> x; norm += double(x) * double(x); }
            if (!(std::cin >> c.numerator >> c.denominator) ||
                c.numerator <= 0 || c.denominator <= 0 || norm == 0)
                throw std::runtime_error("invalid cap row");
            norm = std::sqrt(norm);
            for (int k = 0; k != 4; ++k) c.direction[k] = double(c.normal[k])/norm;
            c.cosine = c.numerator.convert_to<double>() / c.denominator.convert_to<double>() / norm;
        }
        std::fstream stream(argv[2], std::ios::binary | (replay ? std::ios::in : std::ios::out|std::ios::trunc));
        if (!stream) throw std::runtime_error("cannot open witness");
        Cover cover(caps, stream, replay, std::stoull(argv[4]), max_depth);
        std::vector<unsigned> ids(n); std::iota(ids.begin(), ids.end(), 0);
        for (int axis = 0; axis != 4; ++axis)
            for (int sign : {-1, 1}) cover.visit({axis, sign, 0, {0,0,0}}, ids);
        if (replay && stream.peek() != EOF) throw std::runtime_error("trailing bytes");
        if (!replay) { stream.flush(); if (!stream) throw std::runtime_error("write failed"); }
        std::cout << cover.nodes << " " << cover.leaves << " " << cover.depth << "\n";
    } catch (const std::exception& err) { std::cerr << err.what() << "\n"; return 1; }
}
