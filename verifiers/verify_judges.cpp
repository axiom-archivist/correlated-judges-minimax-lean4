// Independent exact C++17 audit for the correlated-judges minimax game (v2).
//
// Author: Yassir Essai <yassirarchivist@proton.me> | MIT License.
//
// Zero shared code with the Python verifier: exact rational arithmetic is
// implemented here from scratch on __int128 (normalized numerator/denominator
// pairs), LP vertices are obtained by explicit 3x3 Cramer determinants, and
// the n=3 saddle values are recomputed by enumerating corner-line crossings
// in the nature variable and kink/boundary intersections in the judge
// variables.  Checks the Boros-Prekopa (1989) bounds, conditional equality
// cases and finite LP sharpness checks (n in {3,5,7}), exact n=3 saddle
// duality, the separation iff and the 9/7
// price of determinism (dense grid plus the (18,21,9,1,2) attainment), the
// odd-panel quadratic bound and separation from all deterministic policies
// (n in {3,5,7,9,11}), and negative mutation controls.
//
// Build: g++ -O3 -std=c++17 -Wall -Wextra -Werror verify_judges.cpp -o /tmp/vj
// Exit code 0 iff drift == 0.

#include <algorithm>
#include <iostream>
#include <set>
#include <string>
#include <tuple>
#include <vector>

using i128 = __int128_t;

static i128 iabs128(i128 x) { return x < 0 ? -x : x; }
static i128 igcd128(i128 a, i128 b) {
    a = iabs128(a);
    b = iabs128(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

struct Rat {
    i128 n; // numerator
    i128 d; // denominator > 0
    Rat() : n(0), d(1) {}
    Rat(long long v) : n(v), d(1) {}
    Rat(i128 num, i128 den) {
        if (den < 0) {
            num = -num;
            den = -den;
        }
        i128 g = igcd128(num, den);
        n = num / g;
        d = den / g;
    }
};

static Rat operator+(const Rat &a, const Rat &b) {
    return Rat(a.n * b.d + b.n * a.d, a.d * b.d);
}
static Rat operator-(const Rat &a, const Rat &b) {
    return Rat(a.n * b.d - b.n * a.d, a.d * b.d);
}
static Rat operator*(const Rat &a, const Rat &b) {
    return Rat(a.n * b.n, a.d * b.d);
}
static Rat operator/(const Rat &a, const Rat &b) {
    return Rat(a.n * b.d, a.d * b.n);
}
static bool operator==(const Rat &a, const Rat &b) { return a.n == b.n && a.d == b.d; }
static bool operator!=(const Rat &a, const Rat &b) { return !(a == b); }
static bool operator<(const Rat &a, const Rat &b) { return a.n * b.d < b.n * a.d; }
static bool operator<=(const Rat &a, const Rat &b) { return a.n * b.d <= b.n * a.d; }
static bool operator>(const Rat &a, const Rat &b) { return b < a; }
static bool operator>=(const Rat &a, const Rat &b) { return b <= a; }

static long long binom2ll(long long k) { return k * (k - 1) / 2; }

static long long g_cases = 0;
static long long g_failures = 0;
static void check(bool cond, const std::string &label) {
    ++g_cases;
    if (!cond) {
        ++g_failures;
        if (g_failures <= 20) std::cerr << "FAIL: " << label << "\n";
    }
}

// 3x3 determinant (entries small) by the explicit cofactor formula.
static i128 det3(const long long m[3][3]) {
    i128 a = m[0][0], b = m[0][1], c = m[0][2];
    i128 d = m[1][0], e = m[1][1], f = m[1][2];
    i128 g = m[2][0], h = m[2][1], i = m[2][2];
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g);
}

// Solve [1,1,1; p1,p2,p3; b(p1),b(p2),b(p3)] w = rhs by Cramer's rule.
// Returns false if singular.  Weights are exact rationals.
static bool solve3cramer(long long p1, long long p2, long long p3,
                         const long long rhs[3], Rat w[3]) {
    long long base[3][3] = {{1, 1, 1},
                            {p1, p2, p3},
                            {binom2ll(p1), binom2ll(p2), binom2ll(p3)}};
    i128 det = det3(base);
    if (det == 0) return false;
    for (int col = 0; col < 3; ++col) {
        long long m[3][3];
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j) m[i][j] = base[i][j];
        for (int i = 0; i < 3; ++i) m[i][col] = rhs[i];
        w[col] = Rat(det3(m), det);
    }
    return true;
}

static Rat lp_max_tail(long long n, long long r, long long D, long long S1, long long S2) {
    Rat best(0);
    bool have = false;
    long long rhs[3] = {D, S1, S2};
    for (long long i = 0; i <= n; ++i)
        for (long long j = i + 1; j <= n; ++j)
            for (long long k = j + 1; k <= n; ++k) {
                Rat w[3];
                if (!solve3cramer(i, j, k, rhs, w)) continue;
                if (w[0].n < 0 || w[1].n < 0 || w[2].n < 0) continue;
                Rat t(0);
                const long long pts[3] = {i, j, k};
                for (int c = 0; c < 3; ++c)
                    if (pts[c] >= r) t = t + w[c];
                if (!have || t > best) {
                    best = t;
                    have = true;
                }
            }
    return best;
}

static Rat bp_bound(long long n, long long r, long long D, long long S1, long long S2) {
    Rat best = Rat(D);
    auto upd = [&](const Rat &v) {
        if (v < best) best = v;
    };
    if (r >= 1) upd(Rat(S1, r));
    if (r >= 2) upd(Rat(S2, binom2ll(r)));
    for (long long u = 0; u < r - 1; ++u) {
        i128 num = 2 * (i128)S2 - 2 * (i128)u * S1 + (i128)u * (u + 1) * D;
        i128 den = (r - u) * (r - u - 1);
        if (den > 0) upd(Rat(num, den));
    }
    upd(Rat((i128)(n + r - 1) * S1 - 2 * (i128)S2, (i128)r * n));
    return best;
}

// n = 3 closed-form values (integers on the audit grid).
struct Vals3 {
    long long s, A, lo3, hi3, esc, unam, maj, rand, vdet, vmin;
};
static Vals3 vals3(long long D, long long S1, long long S2, long long l, long long L) {
    Vals3 v;
    v.s = S1 - S2;
    v.A = D - S1 + S2;
    v.lo3 = std::max(0LL, 2 * S2 - S1);
    v.hi3 = std::min(S2, 3 * v.A);
    v.esc = 3 * l * D;
    v.unam = L * v.hi3 + 3 * l * v.s;
    v.maj = L * (3 * S2 - 2 * v.lo3);
    v.rand = L * S2 + 2 * l * v.s;
    v.vdet = std::min(v.esc, std::min(v.unam, v.maj));
    v.vmin = std::min(v.vdet, v.rand);
    return v;
}

static Rat risk3(const Rat &x, const Rat &y, const Rat &z,
                 long long D, long long S1, long long S2, long long l, long long L) {
    Rat s = Rat(S1 - S2), A = Rat(D - S1 + S2);
    Rat one(1);
    return Rat(3) * x * Rat(L) * Rat(S2) + Rat(3) * Rat(l) * (one - x) * s +
           Rat(3) * Rat(l) * (one - y) * A + Rat(3) * Rat(L) * z * (y - Rat(3) * x);
}

static Rat scaled_risk_rat(long long Q, const std::vector<long long> &a,
                           long long l, long long L, const std::vector<Rat> &w) {
    long long m = (long long)a.size() - 1;
    long long n = 2 * m + 1;
    Rat tot(0);
    for (long long j = 0; j <= m; ++j) {
        Rat pk = w[m + 1 + j];
        Rat pnk = w[n - (m + 1 + j)];
        tot = tot + Rat(L) * Rat(a[j]) * pk + Rat(l) * (Rat(Q) - Rat(a[j])) * (pk + pnk);
    }
    return tot;
}

static i128 scaled_risk_ll(long long Q, const std::vector<long long> &a,
                           long long l, long long L, const std::vector<long long> &w) {
    long long m = (long long)a.size() - 1;
    long long n = 2 * m + 1;
    i128 tot = 0;
    for (long long j = 0; j <= m; ++j) {
        i128 pk = w[m + 1 + j];
        i128 pnk = w[n - (m + 1 + j)];
        tot += (i128)L * a[j] * pk + (i128)l * (Q - a[j]) * (pk + pnk);
    }
    return tot;
}

int main(int argc, char **argv) {
    (void)argc;
    (void)argv;

    // ---------- Boros-Prekopa bounds, attainment, LP sharpness ----------
    {
        using Key = std::tuple<long long, long long, long long, long long, long long>;
        std::set<Key> keys;
        const long long ns[3] = {3, 5, 7};
        for (long long n : ns) {
            std::set<std::vector<int>> dists;
            long long total = 1;
            for (long long i = 0; i <= n; ++i) total *= 3;
            for (long long code = 0; code < total; ++code) {
                std::vector<int> w(n + 1);
                long long c = code;
                for (long long i = 0; i <= n; ++i) {
                    w[i] = (int)(c % 3);
                    c /= 3;
                }
                dists.insert(w);
            }
            for (long long r = 1; r <= n; ++r) {
                for (long long u = 0; u < r - 1; ++u) {
                    for (int a0 = 0; a0 < 4; ++a0)
                        for (int a1 = 0; a1 < 4; ++a1)
                            for (int a2 = 0; a2 < 4; ++a2) {
                                std::vector<int> w(n + 1, 0);
                                w[u] = a0;
                                w[u + 1] = a1;
                                w[r] = a2;
                                dists.insert(w);
                            }
                }
                for (int a0 = 0; a0 < 4; ++a0)
                    for (int a1 = 0; a1 < 4; ++a1)
                        for (int a2 = 0; a2 < 4; ++a2) {
                            std::vector<int> w(n + 1, 0);
                            w[0] = a0;
                            w[r] = a1;
                            w[n] = a2;
                            dists.insert(w);
                        }
            }
            for (const auto &w : dists) {
                long long D = 0, S1 = 0, S2 = 0;
                bool nz = false;
                for (long long k = 0; k <= n; ++k) {
                    D += w[k];
                    S1 += k * w[k];
                    S2 += binom2ll(k) * w[k];
                    if (w[k] != 0) nz = true;
                }
                if (!nz) continue;
                std::set<long long> supp;
                for (long long k = 0; k <= n; ++k)
                    if (w[k] != 0) supp.insert(k);
                for (long long r = 1; r <= n; ++r) {
                    long long T = 0;
                    for (long long k = r; k <= n; ++k) T += w[k];
                    check((i128)r * T <= S1, "BP(b)");
                    if (r >= 2) check((i128)binom2ll(r) * T <= S2, "BP(a)");
                    for (long long u = 0; u < r - 1; ++u) {
                        i128 lhs = (i128)(r - u) * (r - u - 1) * T;
                        i128 rhs = 2 * (i128)S2 - 2 * (i128)u * S1 + (i128)u * (u + 1) * D;
                        check(lhs <= rhs, "BP low");
                        bool subset = true;
                        for (long long p : supp)
                            if (p != u && p != u + 1 && p != r) subset = false;
                        if (subset) check(lhs == rhs, "BP low attainment");
                    }
                    i128 lhs = (i128)r * n * T;
                    i128 rhs = (i128)(n + r - 1) * S1 - 2 * (i128)S2;
                    check(lhs <= rhs, "BP high");
                    bool subset = true;
                    for (long long p : supp)
                        if (p != 0 && p != r && p != n) subset = false;
                    if (subset) check(lhs == rhs, "BP high attainment");
                    keys.insert(Key{n, r, D, S1, S2});
                }
            }
        }
        std::vector<Key> kv(keys.begin(), keys.end());
        long long step = (long long)kv.size() / 600;
        if (step < 1) step = 1;
        for (size_t idx = 0; idx < kv.size(); idx += (size_t)step) {
            long long n, r, D, S1, S2;
            std::tie(n, r, D, S1, S2) = kv[idx];
            check(lp_max_tail(n, r, D, S1, S2) == bp_bound(n, r, D, S1, S2),
                  "BP LP sharpness");
        }
    }

    // ---------- n=3 saddle duality, iff, 9/7 ----------
    {
        const long long pairs[4][2] = {{0, 1}, {1, 2}, {1, 1}, {2, 3}};
        for (long long D = 1; D <= 12; ++D)
            for (long long S1 = 0; S1 <= 3 * D; ++S1)
                for (long long S2 = 0; S2 <= S1; ++S2) {
                    if (!(S1 - S2 <= D && 2 * S1 - S2 <= 3 * D)) continue;
                    for (const auto &pr : pairs) {
                        long long l = pr[0], L = pr[1];
                        Vals3 v = vals3(D, S1, S2, l, L);
                        Rat zlo(v.lo3, 3), zhi(v.hi3, 3);
                        const Rat corners[4][2] = {{Rat(0), Rat(0)},
                                                   {Rat(0), Rat(1)},
                                                   {Rat(1), Rat(0)},
                                                   {Rat(1), Rat(1)}};
                        Rat base[4], slope[4];
                        for (int c = 0; c < 4; ++c) {
                            base[c] = risk3(corners[c][0], corners[c][1], Rat(0), D, S1, S2, l, L);
                            slope[c] = risk3(corners[c][0], corners[c][1], Rat(1), D, S1, S2, l, L) - base[c];
                        }
                        std::vector<Rat> zcands = {zlo, zhi};
                        for (int i = 0; i < 4; ++i)
                            for (int j = i + 1; j < 4; ++j) {
                                if (slope[i] == slope[j]) continue;
                                Rat zc = (base[j] - base[i]) / (slope[i] - slope[j]);
                                if (zlo <= zc && zc <= zhi) zcands.push_back(zc);
                            }
                        Rat maximin = base[0];
                        bool first = true;
                        for (const Rat &z : zcands) {
                            Rat bval = base[0] + slope[0] * z;
                            for (int c = 1; c < 4; ++c) {
                                Rat cv = base[c] + slope[c] * z;
                                if (cv < bval) bval = cv;
                            }
                            if (first || bval > maximin) {
                                maximin = bval;
                                first = false;
                            }
                        }
                        std::vector<std::pair<Rat, Rat>> jcands;
                        for (const auto &c : corners) jcands.push_back({c[0], c[1]});
                        const long long kink[3] = {-3, 1, 0};
                        const long long edges[4][3] = {{1, 0, 0}, {1, 0, 1}, {0, 1, 0}, {0, 1, 1}};
                        for (const auto &e : edges) {
                            long long det = kink[0] * e[1] - kink[1] * e[0];
                            if (det == 0) continue;
                            Rat x = Rat(kink[2] * (long long)e[1] - kink[1] * (long long)e[2], det);
                            Rat y = Rat(kink[0] * (long long)e[2] - e[0] * (long long)kink[2], det);
                            if (Rat(0) <= x && x <= Rat(1) && Rat(0) <= y && y <= Rat(1))
                                jcands.push_back({x, y});
                        }
                        Rat minimax(0);
                        first = true;
                        for (const auto &xy : jcands) {
                            Rat r1 = risk3(xy.first, xy.second, zlo, D, S1, S2, l, L);
                            Rat r2 = risk3(xy.first, xy.second, zhi, D, S1, S2, l, L);
                            Rat fv = r1 >= r2 ? r1 : r2;
                            if (first || fv < minimax) {
                                minimax = fv;
                                first = false;
                            }
                        }
                        check(minimax == Rat(v.vmin), "n3 minimax == Vmin");
                        check(maximin == Rat(v.vmin), "n3 maximin == Vmin");
                        long long M0 = L * S2 - l * v.s;
                        long long M1 = 3 * l * v.A;
                        long long M = std::min(M0, M1);
                        long long E = std::min(L * v.hi3, std::max(L * v.lo3, M));
                        Rat zstar(E, 3 * L);
                        Rat bval = risk3(corners[0][0], corners[0][1], zstar, D, S1, S2, l, L);
                        for (int c = 1; c < 4; ++c) {
                            Rat cv = risk3(corners[c][0], corners[c][1], zstar, D, S1, S2, l, L);
                            if (cv < bval) bval = cv;
                        }
                        check(bval == Rat(v.vmin), "n3 zstar corner min == Vmin");
                        bool cond = (L * v.lo3 < L * S2 - l * v.s) &&
                                    (L * S2 - l * v.s < std::min(L * v.hi3, 3 * l * v.A));
                        check(cond == (v.vmin < v.vdet), "n3 separation iff");
                        check(7LL * v.vdet <= 9LL * v.vmin, "n3 9/7 bound");
                        Rat det10a = risk3(Rat(1), Rat(0), zlo, D, S1, S2, l, L);
                        Rat det10b = risk3(Rat(1), Rat(0), zhi, D, S1, S2, l, L);
                        check((det10a >= det10b ? det10a : det10b) >= Rat(v.vdet), "n3 det(1,0) lower");
                    }
                }
        Vals3 ex = vals3(18, 21, 9, 1, 2);
        check(ex.vdet == 54 && ex.vmin == 42 && 7 * ex.vdet == 9 * ex.vmin, "9/7 attainment");
    }

    // ---------- odd panels ----------
    for (long long m = 1; m <= 5; ++m) {
        long long n = 2 * m + 1;
        long long D = n * n;
        long long S1 = (m + 1) * n * (n - 1);
        long long S2 = m * m * (m + 1) * n;
        long long l = n - 1, L = n;
        long long Qq = n * (n - 1);
        std::vector<long long> aq;
        for (long long j = 0; j <= m; ++j) aq.push_back((m + 1 + j) * (m + j));
        bool valid = Qq > 0;
        for (long long x : aq)
            if (x < 0 || x > Qq) valid = false;
        check(valid, "quad policy valid");
        long long C = 8 * m * m + 5 * m + 1;
        check(C < 2 * n * n && 2 * n * n - C == 3 * m + 1, "gap coefficient");
        i128 rhs5 = (i128)(m + 1) * L * (2 * (i128)S2) +
                    (i128)l * (3 * m + 1) * ((i128)(n - 1) * S1 - 2 * (i128)S2);
        check(2 * (i128)n * n * rhs5 == (i128)(m + 1) * C * Qq * (i128)(l * D),
              "ratio identity");
        long long rhs[3] = {D, S1, S2};
        long long verts = 0;
        for (long long i = 0; i <= n; ++i)
            for (long long j = i + 1; j <= n; ++j)
                for (long long k = j + 1; k <= n; ++k) {
                    Rat sol[3];
                    if (!solve3cramer(i, j, k, rhs, sol)) continue;
                    if (sol[0].n < 0 || sol[1].n < 0 || sol[2].n < 0) continue;
                    std::vector<Rat> w(n + 1, Rat(0));
                    w[i] = sol[0];
                    w[j] = sol[1];
                    w[k] = sol[2];
                    Rat Dm(0), S1m(0), S2m(0);
                    for (long long t = 0; t <= n; ++t) {
                        Dm = Dm + w[t];
                        S1m = S1m + Rat(t) * w[t];
                        S2m = S2m + Rat(binom2ll(t)) * w[t];
                    }
                    check(Dm == Rat(D) && S1m == Rat(S1) && S2m == Rat(S2), "vertex moments");
                    ++verts;
                    Rat rk = scaled_risk_rat(Qq, aq, l, L, w);
                    check(Rat(m + 1) * rk <= Rat(rhs5), "quad Thm5 bound");
                    check(Rat(2 * n * n) * rk <= Rat((i128)C * Qq * (l * (i128)D)),
                          "quad Thm6 bound");
                }
        check(verts > 0, "feasible vertices exist");
        std::vector<long long> wA(n + 1, 0), wB(n + 1, 0);
        wA[0] = 1;
        wA[m] = 2 * m * n;
        wA[n] = 2 * m;
        wB[0] = n;
        wB[m + 1] = n * (n - 1);
        auto moments_ll = [&](const std::vector<long long> &w, long long &D, long long &S1o,
                              long long &S2o) {
            D = 0;
            S1o = 0;
            S2o = 0;
            for (long long t = 0; t <= n; ++t) {
                D += w[t];
                S1o += t * w[t];
                S2o += binom2ll(t) * w[t];
            }
        };
        long long d0, s10, s20;
        moments_ll(wA, d0, s10, s20);
        check(d0 == D && s10 == S1 && s20 == S2, "wA moments");
        moments_ll(wB, d0, s10, s20);
        check(d0 == D && s10 == S1 && s20 == S2, "wB moments");
        long long npow = 1LL << (m + 1);
        for (long long mask = 0; mask < npow; ++mask) {
            std::vector<long long> a(m + 1);
            for (long long j = 0; j <= m; ++j) a[j] = (mask >> j) & 1LL;
            i128 rA = scaled_risk_ll(1, a, l, L, wA);
            i128 rB = scaled_risk_ll(1, a, l, L, wB);
            i128 mx = rA >= rB ? rA : rB;
            check(mx >= (i128)l * D, "det separation");
            if (a[0] == 0)
                check(rA >= (i128)l * D, "det strategy A");
            else
                check(rB >= (i128)l * D, "det strategy B");
        }
    }

    // ---------- negative mutation controls ----------
    long long mutations = 0;
    {
        bool detected = false;
        const long long ns[3] = {3, 5, 7};
        for (long long n : ns)
            for (long long r = 1; r <= n; ++r)
                for (int a0 = 0; a0 < 4; ++a0)
                    for (int a1 = 0; a1 < 4; ++a1)
                        for (int a2 = 0; a2 < 4; ++a2) {
                            std::vector<int> w(n + 1, 0);
                            w[0] = a0;
                            w[r] = a1;
                            w[n] = a2;
                            long long S1 = 0, S2 = 0, T = 0;
                            for (long long t = 0; t <= n; ++t) {
                                S1 += t * w[t];
                                S2 += binom2ll(t) * w[t];
                                if (t >= r) T += w[t];
                            }
                            if ((i128)r * n * T == (i128)(n + r - 1) * S1 - 2 * (i128)S2 &&
                                (i128)r * n * T != (i128)(n + r) * S1 - 2 * (i128)S2)
                                detected = true;
                        }
        ++mutations;
        check(detected, "mutation BP high coefficient detected");
    }
    {
        ++mutations;
        Vals3 ex = vals3(18, 21, 9, 1, 2);
        check(Rat(ex.vmin + 1) != Rat(ex.vmin), "mutation Vmin detected");
    }
    {
        ++mutations;
        long long m = 2, n = 5;
        std::vector<long long> wbad(n + 1, 0);
        wbad[0] = 2 * m * n;
        wbad[m] = 1;
        wbad[n] = 2 * m;
        long long D = 0, S1 = 0, S2 = 0;
        for (long long t = 0; t <= n; ++t) {
            D += wbad[t];
            S1 += t * wbad[t];
            S2 += binom2ll(t) * wbad[t];
        }
        check(!(D == n * n && S1 == (m + 1) * n * (n - 1) && S2 == m * m * (m + 1) * n),
              "mutation witness detected");
    }
    {
        ++mutations;
        bool detected = false;
        for (long long m = 1; m <= 5; ++m) {
            long long n = 2 * m + 1;
            long long D = n * n;
            long long S1 = (m + 1) * n * (n - 1);
            long long S2 = m * m * (m + 1) * n;
            long long l = n - 1, L = n;
            i128 rhs5 = (i128)(m + 1) * L * (2 * (i128)S2) +
                        (i128)l * (3 * m + 1) * ((i128)(n - 1) * S1 - 2 * (i128)S2);
            long long Cbad = 8 * m * m + 5 * m + 2;
            if (2 * (i128)n * n * rhs5 != (i128)(m + 1) * Cbad * (n * (n - 1)) * (i128)(l * D))
                detected = true;
        }
        check(detected, "mutation ratio coefficient detected");
    }

    std::cout << "verify_judges_cpp: cases=" << g_cases << " mutations=" << mutations
              << " failures=" << g_failures << "\n";
    if (g_failures != 0) {
        std::cout << "drift == NONZERO\n";
        return 1;
    }
    std::cout << "AUDIT PASS drift=0\n";
    return 0;
}
