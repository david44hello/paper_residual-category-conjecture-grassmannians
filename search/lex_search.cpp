// lex_search.cpp - complete breadth-first search of the canonical staircase reduction graph from short diagrams.
// Version v1, December 17, 2026. Author: Dave Goel. Copyright (C) Dave Goel 2026--now. Apache License 2.0.
//
// Companion to Section 6.5 of the paper "Fonarev's (2013) Fullness Conjecture Proved for Every Grassmannian".
// Build:  g++ -O3 -march=native -std=c++17 -pthread -o lex_search lex_search.cpp
// Run:    ./lex_search all 2 24 8        (every short diagram with 2 <= n <= 24, 8 threads; results_n_2_to_24.txt)
//         ./lex_search one 18 30 8 0,1,2,3,6,8,10,11,12,15,16,17,18,21,23,25,26,27       (results_gr_18_30.txt)
//
// A state X (k-subset of Z, span <= n-1) is stored as (Z mod n as an n-bit mask, min X).  Reading lambda(Z,a) as the
// integer rotr(Z,a) turns the lexicographic order of diagrams into the order of integers (largest difference decides).
// For every short diagram mu (mask Z0, a*(Z0)=0, period p) the search starts at H0 = W(Z0,p) and visits EVERY reachable
// state.  It counts states Z != Z0 of period < n with rotr(Z,a*(Z)) <= Z0 ("lex violations"; expected 0).
// Modes:  all NMIN NMAX THREADS     every short diagram of every Gr(k,n), diagrams in parallel
//         one K N THREADS r1,r2,..  one diagram given by Z0 cap [0,n-1], one parallel search
// Output: short = short diagrams of Gr(k,n); R = sum of their periods (the rank R_{k,n}); max_states = largest single search;
//         states = visited states; base = BASE states; short_states = visited states with Z != Z0 and period < n;
//         short_base = those that are BASE; period_drops = short_states of period <= p; violations = lex violations.
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <sstream>
#include <string>
#include <thread>
#include <vector>
using u64 = uint64_t;
using u32 = uint32_t;

struct Ctx { int n, k; u32 full; std::vector<int> primes; std::vector<uint8_t> astar; };

static inline u32 rotr(u32 z, int a, int n, u32 full) { return a ? ((z >> a) | (z << (n - a))) & full : z; }
[[noreturn]] static void die(const char* msg) { fprintf(stderr, "FATAL: %s\n", msg); exit(3); }

static uint8_t compute_astar(u32 z, const Ctx& cc) {
    int height = 0, low = 0; u32 minima = 1;
    for (int r = 0; r < cc.n - 1; ++r) {
        height += ((z >> r) & 1) ? cc.n - cc.k : -cc.k;
        if (height < low) { low = height; minima = 0; }
        if (height == low) minima |= u32(1) << (r + 1);
    }
    if (minima & ~z) die("global minimum outside Z");
    u32 best = 0; int arg = -1;
    for (u32 mm = minima; mm; mm &= mm - 1) {
        int a = __builtin_ctz(mm); u32 val = rotr(z, a, cc.n, cc.full);
        if (arg < 0 || val < best) { best = val; arg = a; }
    }
    return uint8_t(arg);
}

static Ctx make_ctx(int k, int n, int threads) {
    Ctx cc; cc.n = n; cc.k = k; cc.full = (n == 32) ? ~u32(0) : (u32(1) << n) - 1;
    int g = std::gcd(k, n);
    for (int q = 2; q <= g; ++q) if (g % q == 0) { bool pr = true; for (int s = 2; s * s <= q; ++s) if (q % s == 0) pr = false; if (pr) cc.primes.push_back(q); }
    cc.astar.assign(size_t(1) << n, 255);
    std::vector<std::thread> pool; size_t total = size_t(1) << n;
    for (int t = 0; t < threads; ++t) pool.emplace_back([&, t] {
        for (size_t z = total * t / threads; z < total * (t + 1) / threads; ++z)
            if (__builtin_popcount(u32(z)) == k) cc.astar[z] = compute_astar(u32(z), cc);
    });
    for (auto& th : pool) th.join();
    return cc;
}

static inline bool is_short(u32 z, const Ctx& cc) {
    for (int q : cc.primes) if (rotr(z, cc.n / q, cc.n, cc.full) == z) return true;
    return false;
}
static int period(u32 z, const Ctx& cc) { for (int d = 1; d <= cc.n; ++d) if (cc.n % d == 0 && rotr(z, d, cc.n, cc.full) == z) return d; return cc.n; }

struct Stats { u64 states = 0, base = 0, shortStates = 0, shortBase = 0, violations = 0, periodDrops = 0; 
    void add(const Stats& o) { states += o.states; base += o.base; shortStates += o.shortStates; shortBase += o.shortBase; violations += o.violations; periodDrops += o.periodDrops; } };

template <class Push> static void expand(u32 z, int low, u32 z0, int p, const Ctx& cc, Stats& st, Push push) {
    const int n = cc.n; const int as = cc.astar[z];
    ++st.states;
    if (z != z0 && is_short(z, cc)) {
        ++st.shortStates; if (low == as) ++st.shortBase;
        if (rotr(z, as, n, cc.full) <= z0) ++st.violations;
        if (period(z, cc) <= p) ++st.periodDrops;
    }
    if (low == as) { ++st.base; return; }
    u32 rot = rotr(z, low, n, cc.full);                     // X - min X as a subset of [0,n-1], contains 0
    if (!(rot & 1)) die("min X not in Z");
    if (low < as) {                                         // TAIL: delete min X, insert zz in (min, min+n]
        u32 rest = rot & ~u32(1); int second = rest ? __builtin_ctz(rest) : n;
        for (int zz = 1; zz <= n; ++zz) {
            if (zz < n && ((rest >> zz) & 1)) continue;
            int nl = low + std::min(zz, second);
            if (nl >= n) die("TAIL edge leaves the invariant box");
            push((z & ~(u32(1) << low)) | (u32(1) << ((low + zz) % n)), nl);
        }
    } else {                                                // HEAD: delete max X, insert vv in [max-n, max)
        int top = 31 - __builtin_clz(rot); u32 rest = rot & ~(u32(1) << top); int first = rest ? 0 : 1 << 20;
        u32 zrest = z & ~(u32(1) << ((low + top) % n));
        for (int vv = top - n; vv < top; ++vv) {
            if (vv >= 0 && ((rest >> vv) & 1)) continue;
            int nl = low + std::min(vv, first);
            if (nl < 0) die("HEAD edge goes below 0");
            push(zrest | (u32(1) << ((low + vv) % n)), nl);
        }
    }
}

static Stats search_serial(u32 z0, int p, const Ctx& cc, std::vector<u64>& seen) {
    std::fill(seen.begin(), seen.end(), 0); Stats st; std::vector<u64> stack;
    auto push = [&](u32 z, int low) { u64 id = u64(z) * cc.n + low; u64 bit = u64(1) << (id & 63); if (seen[id >> 6] & bit) return; seen[id >> 6] |= bit; stack.push_back(u64(z) << 8 | low); };
    push(z0, p);
    while (!stack.empty()) { u64 cur = stack.back(); stack.pop_back(); expand(u32(cur >> 8), int(cur & 255), z0, p, cc, st, push); }
    return st;
}

static Stats search_parallel(u32 z0, int p, const Ctx& cc, int threads) {
    size_t words = ((size_t(1) << cc.n) * cc.n + 63) / 64;
    std::vector<std::atomic<u64>> seen(words); Stats total; std::vector<u64> frontier{u64(z0) << 8 | u64(p)};
    { u64 id = u64(z0) * cc.n + p; seen[id >> 6] |= u64(1) << (id & 63); }
    for (int level = 0; !frontier.empty(); ++level) {
        std::vector<std::vector<u64>> nexts(threads); std::vector<Stats> sts(threads); std::atomic<size_t> cursor{0}; std::vector<std::thread> pool;
        for (int t = 0; t < threads; ++t) pool.emplace_back([&, t] {
            auto push = [&](u32 z, int low) { u64 id = u64(z) * cc.n + low; u64 bit = u64(1) << (id & 63);
                if (seen[id >> 6].load(std::memory_order_relaxed) & bit) return;
                if (!(seen[id >> 6].fetch_or(bit, std::memory_order_relaxed) & bit)) nexts[t].push_back(u64(z) << 8 | low); };
            for (size_t at; (at = cursor.fetch_add(4096)) < frontier.size();)
                for (size_t idx = at; idx < std::min(at + 4096, frontier.size()); ++idx) expand(u32(frontier[idx] >> 8), int(frontier[idx] & 255), z0, p, cc, sts[t], push);
        });
        for (auto& th : pool) th.join();
        for (auto& st : sts) total.add(st);
        fprintf(stderr, "level %d frontier %zu states %llu violations %llu\n", level, frontier.size(), (unsigned long long)total.states, (unsigned long long)total.violations);
        frontier.clear(); frontier.shrink_to_fit();
        for (auto& nx : nexts) { frontier.insert(frontier.end(), nx.begin(), nx.end()); std::vector<u64>().swap(nx); }
    }
    return total;
}

static void print_stats(const char* head, const Stats& st) {
    printf("%s states=%llu base=%llu short_states=%llu short_base=%llu period_drops=%llu violations=%llu\n", head, (unsigned long long)st.states, (unsigned long long)st.base,
           (unsigned long long)st.shortStates, (unsigned long long)st.shortBase, (unsigned long long)st.periodDrops, (unsigned long long)st.violations); fflush(stdout);
}

static void run_all(int nmin, int nmax, int threads) {
    Stats grand; u64 diagrams = 0, grass = 0;
    for (int n = nmin; n <= nmax; ++n) for (int k = 1; k < n; ++k) {
        ++grass; if (std::gcd(k, n) == 1) continue;
        Ctx cc = make_ctx(k, n, threads); std::vector<u32> starts; u64 rank = 0;
        for (size_t z = 0; z < cc.astar.size(); ++z) if (cc.astar[z] == 0 && is_short(u32(z), cc)) { starts.push_back(u32(z)); rank += period(u32(z), cc); }
        std::vector<Stats> sts(starts.size()); std::atomic<size_t> cursor{0}; std::vector<std::thread> pool; int use = std::min<int>(threads, starts.size());
        for (int t = 0; t < use; ++t) pool.emplace_back([&] { std::vector<u64> seen(((size_t(1) << n) * n + 63) / 64);
            for (size_t at; (at = cursor.fetch_add(1)) < starts.size();) sts[at] = search_serial(starts[at], period(starts[at], cc), cc, seen); });
        for (auto& th : pool) th.join();
        Stats sum; u64 biggest = 0; for (auto& st : sts) { sum.add(st); biggest = std::max(biggest, st.states); }
        char head[160]; snprintf(head, sizeof head, "Gr(%d,%d) short=%zu R=%llu max_states=%llu", k, n, starts.size(), (unsigned long long)rank, (unsigned long long)biggest);
        print_stats(head, sum);
        if (n == 18 && k == 6) for (size_t ii = 0; ii < starts.size(); ++ii) { char hh[80]; snprintf(hh, sizeof hh, "   Z0=%#x p=%d", starts[ii], period(starts[ii], cc)); print_stats(hh, sts[ii]); }
        grand.add(sum); diagrams += starts.size();
    }
    char head[160]; snprintf(head, sizeof head, "TOTAL n=%d..%d grassmannians=%llu short_diagrams=%llu", nmin, nmax, (unsigned long long)grass, (unsigned long long)diagrams); print_stats(head, grand); printf("DONE\n");
}

static void run_one(int k, int n, int threads, const std::string& list) {
    u32 z0 = 0; std::stringstream ss(list); for (std::string tok; std::getline(ss, tok, ',');) z0 |= u32(1) << atoi(tok.c_str());
    if (__builtin_popcount(z0) != k) die("diagram does not have k elements");
    Ctx cc = make_ctx(k, n, threads); if (cc.astar[z0] != 0 || !is_short(z0, cc)) die("not a normalized short diagram");
    int p = period(z0, cc); Stats st = search_parallel(z0, p, cc, threads);
    char head[160]; snprintf(head, sizeof head, "ONE Gr(%d,%d) Z0=%#x p=%d", k, n, z0, p); print_stats(head, st); printf("DONE\n");
}

int main(int argc, char** argv) {
    if (argc == 5 && !strcmp(argv[1], "all")) run_all(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]));
    else if (argc == 6 && !strcmp(argv[1], "one")) run_one(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), argv[5]);
    else die("usage: lex_search all NMIN NMAX THREADS | one K N THREADS r1,r2,...");
    return 0;
}
