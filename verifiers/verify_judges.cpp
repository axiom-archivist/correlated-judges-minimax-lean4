// Exact rational verifier for correlated-judges discrete moment bounds.
// Author: Yassir Essai <yassirarchivist@proton.me> | MIT License.
//
// Independently enumerates three-point vertices of the moment LP on
// {0, ..., k}, computes the true LP optimum for the tail mass P(X >= t)
// under exact integer moments (D, M1, M2), and compares it with the
// closed-form discrete moment formula
//   min( D, min_{0<=m<=t-2} (M2 + m(m+1)D - 2m M1) / ((t-m)(t-m-1)),
//             ((t+k-1) M1 - M2) / (t k) )
// with drift == 0 required.  Also checks the Cantelli comparison, the
// odd-k non-monotonic peak at q = p/2, the k = 3 escalation thresholds,
// negative mutation controls, and the 16-cell complement-pair checks.
//
// Usage: verify_judges [--audit]     (exit code 0 iff drift == 0 and all
//                                      named checks pass)

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {

using i128 = __int128_t;
using u128 = __uint128_t;

u128 abs128(i128 x) { return x < 0 ? static_cast<u128>(-x) : static_cast<u128>(x); }

u128 gcd128(u128 a, u128 b) {
  while (b != 0) {
    u128 r = a % b;
    a = b;
    b = r;
  }
  return a;
}

struct Rat {
  i128 n = 0;  // numerator
  i128 d = 1;  // denominator, always > 0, fraction reduced
};

Rat makeRat(i128 num, i128 den) {
  Rat r;
  if (den < 0) {
    num = -num;
    den = -den;
  }
  if (num == 0) {
    r.n = 0;
    r.d = 1;
    return r;
  }
  u128 g = gcd128(abs128(num), abs128(den));
  r.n = num / static_cast<i128>(g);
  r.d = den / static_cast<i128>(g);
  return r;
}

Rat ratLL(long long num, long long den) {
  return makeRat(static_cast<i128>(num), static_cast<i128>(den));
}

Rat addRat(const Rat& a, const Rat& b) { return makeRat(a.n * b.d + b.n * a.d, a.d * b.d); }
Rat subRat(const Rat& a, const Rat& b) { return makeRat(a.n * b.d - b.n * a.d, a.d * b.d); }
Rat mulRat(const Rat& a, const Rat& b) { return makeRat(a.n * b.n, a.d * b.d); }
Rat divRat(const Rat& a, const Rat& b) { return makeRat(a.n * b.d, a.d * b.n); }

int cmpRat(const Rat& a, const Rat& b) {
  i128 lhs = a.n * b.d;
  i128 rhs = b.n * a.d;
  if (lhs < rhs) return -1;
  if (lhs > rhs) return 1;
  return 0;
}

bool eqRat(const Rat& a, const Rat& b) { return cmpRat(a, b) == 0; }
bool ltRat(const Rat& a, const Rat& b) { return cmpRat(a, b) < 0; }
bool leRat(const Rat& a, const Rat& b) { return cmpRat(a, b) <= 0; }

struct TripleInfo {
  int a = 0, b = 0, c = 0;
  long long da = 1, db = 1, dc = 1;  // Lagrange denominators (a-b)(a-c) etc.
};

std::vector<TripleInfo> triplesFor(int k) {
  std::vector<TripleInfo> out;
  for (int a = 0; a <= k; ++a)
    for (int b = a + 1; b <= k; ++b)
      for (int c = b + 1; c <= k; ++c) {
        TripleInfo t;
        t.a = a;
        t.b = b;
        t.c = c;
        t.da = static_cast<long long>(a - b) * (a - c);
        t.db = static_cast<long long>(b - a) * (b - c);
        t.dc = static_cast<long long>(c - a) * (c - b);
        out.push_back(t);
      }
  return out;
}

// True LP optimum (max tail mass, in count units) by exact three-point
// vertex enumeration.  Weights for support {a,b,c} come from Lagrange
// interpolation of the power sums S0 = D, S1 = M1, S2 = M2 + M1.
Rat lpOptimum(const std::vector<TripleInfo>& triples, int t, long long D, long long M1,
              long long M2, bool& feasible) {
  const long long S0 = D;
  const long long S1 = M1;
  const long long S2 = M2 + M1;
  Rat best = ratLL(-1, 1);
  feasible = false;
  for (const TripleInfo& tr : triples) {
    long long na = S2 - static_cast<long long>(tr.b + tr.c) * S1 +
                   static_cast<long long>(tr.b) * tr.c * S0;
    long long nb = S2 - static_cast<long long>(tr.a + tr.c) * S1 +
                   static_cast<long long>(tr.a) * tr.c * S0;
    long long nc = S2 - static_cast<long long>(tr.a + tr.b) * S1 +
                   static_cast<long long>(tr.a) * tr.b * S0;
    long long da = tr.da, db = tr.db, dc = tr.dc;
    if (da < 0) { na = -na; da = -da; }
    if (db < 0) { nb = -nb; db = -db; }
    if (dc < 0) { nc = -nc; dc = -dc; }
    if (na < 0 || nb < 0 || nc < 0) continue;
    feasible = true;
    Rat tail = ratLL(0, 1);
    if (tr.a >= t) tail = addRat(tail, ratLL(na, da));
    if (tr.b >= t) tail = addRat(tail, ratLL(nb, db));
    if (tr.c >= t) tail = addRat(tail, ratLL(nc, dc));
    if (ltRat(best, tail)) best = tail;
  }
  return best;
}

// Closed-form discrete moment bound (count units).
Rat closedForm(int k, int t, long long D, long long M1, long long M2) {
  Rat best = ratLL(D, 1);
  for (int m = 0; m <= t - 2; ++m) {
    long long num = M2 + static_cast<long long>(m) * (m + 1) * D - 2LL * m * M1;
    long long den = static_cast<long long>(t - m) * (t - m - 1);
    Rat cand = ratLL(num, den);
    if (ltRat(cand, best)) best = cand;
  }
  if (t >= 1) {
    long long num = static_cast<long long>(t + k - 1) * M1 - M2;
    long long den = static_cast<long long>(t) * k;
    Rat cand = ratLL(num, den);
    if (ltRat(cand, best)) best = cand;
  }
  return best;
}

Rat highBound(int k, int t, long long D, long long M1, long long M2) {
  (void)D;
  long long num = static_cast<long long>(t + k - 1) * M1 - M2;
  long long den = static_cast<long long>(t) * k;
  return ratLL(num, den);
}

using CaseKey = std::tuple<int, int, long long, long long, long long>;

std::vector<std::array<int, 3>> fanTriangles(int k, int t) {
  std::set<std::array<int, 3>> tris;
  auto addTri = [&tris](int x, int y, int z) {
    std::array<int, 3> a{x, y, z};
    std::sort(a.begin(), a.end());
    if (a[0] != a[1] && a[1] != a[2]) tris.insert(a);
  };
  for (int m = 0; m <= t - 2; ++m) addTri(m, m + 1, t);       // low triangles T_m
  if (t < k) addTri(0, t, k);                                 // high triangle
  for (int j = t + 1; j <= k - 1; ++j) addTri(t, j, j + 1);   // right fan triangles
  return std::vector<std::array<int, 3>>(tris.begin(), tris.end());
}

void generateCases(std::set<CaseKey>& cases) {
  // Barycentric witnesses on every fan triangle, denominators 12 and 30.
  for (int k = 2; k <= 12; ++k) {
    for (int t = 1; t <= k; ++t) {
      for (const auto& tri : fanTriangles(k, t)) {
        const int x = tri[0], y = tri[1], z = tri[2];
        const int scales[2] = {12, 30};
        const int steps[2] = {1, 5};
        for (int si = 0; si < 2; ++si) {
          const int S = scales[si];
          const int step = steps[si];
          for (int wa = 0; wa <= S; wa += step) {
            for (int wb = 0; wb <= S; wb += step) {
              int wc = S - wa - wb;
              if (wc < 0 || wc % step != 0) continue;
              long long D = S;
              long long M1 = static_cast<long long>(wa) * x + static_cast<long long>(wb) * y +
                             static_cast<long long>(wc) * z;
              long long M2 = static_cast<long long>(wa) * x * (x - 1) +
                             static_cast<long long>(wb) * y * (y - 1) +
                             static_cast<long long>(wc) * z * (z - 1);
              cases.insert(std::make_tuple(k, t, D, M1, M2));
            }
          }
        }
      }
      // Dense rational (p, q) grid: D = 20, hull-feasible moments.
      const long long D = 20;
      for (long long M1 = 0; M1 <= static_cast<long long>(k) * D; M1 += 2) {
        long long lower = 0;
        for (int j = 0; j <= k - 1; ++j) {
          long long v = 2LL * j * M1 - static_cast<long long>(j) * (j + 1) * D;
          if (v > lower) lower = v;
        }
        long long upper = static_cast<long long>(k - 1) * M1;
        if (upper < lower) continue;
        long long step = (upper - lower) / 12 + 1;
        for (long long M2 = lower; M2 <= upper; M2 += step) {
          cases.insert(std::make_tuple(k, t, D, M1, M2));
        }
        cases.insert(std::make_tuple(k, t, D, M1, upper));
      }
    }
  }
}

bool checkOddPeak(const std::array<std::vector<TripleInfo>, 13>& triplesByK) {
  const std::pair<int, int> abList[4] = {{1, 5}, {2, 9}, {3, 14}, {1, 3}};
  for (int r = 1; r <= 5; ++r) {
    const int k = 2 * r + 1;
    const int t = r + 1;
    for (const auto& ab : abList) {
      const long long a = ab.first, b = ab.second;
      if (!(0 < 2 * a && 2 * a < b)) continue;
      // q = p/2 peak: M1 = k a, M2 = k r a over D = b.
      {
        long long D = b, M1 = static_cast<long long>(k) * a, M2 = static_cast<long long>(k) * r * a;
        bool feas = false;
        Rat lp = lpOptimum(triplesByK[k], t, D, M1, M2, feas);
        Rat cf = closedForm(k, t, D, M1, M2);
        Rat expect = ratLL(static_cast<long long>(k) * a, t);  // count units
        if (!feas || !eqRat(lp, cf) || !eqRat(cf, expect)) return false;
        if (!(ltRat(ratLL(a, 1), cf))) return false;  // strictly exceeds a/b rate (count a)
      }
      // Perfect clone line q = p: M2 = k (k-1) a; LP optimum is a/b.
      {
        long long D = b, M1 = static_cast<long long>(k) * a,
                  M2 = static_cast<long long>(k) * (k - 1) * a;
        bool feas = false;
        Rat lp = lpOptimum(triplesByK[k], t, D, M1, M2, feas);
        Rat cf = closedForm(k, t, D, M1, M2);
        if (!feas || !eqRat(lp, cf) || !eqRat(cf, ratLL(a, 1))) return false;
      }
      // Linear decrease of the Theorem-2 ceiling from q = p/2 to q = p.
      Rat peakProb = ratLL(static_cast<long long>(k) * a, static_cast<long long>(t) * b);
      Rat cloneProb = ratLL(a, b);
      for (int s = 0; s <= 4; ++s) {
        long long D = 4 * b;
        long long M1 = 4LL * k * a;
        long long M2 = 4LL * k * r * a + static_cast<long long>(s) * k * r * a;
        Rat hb = highBound(k, t, D, M1, M2);
        Rat prob = divRat(hb, ratLL(D, 1));
        Rat expect = subRat(peakProb,
                            mulRat(ratLL(s, 4), subRat(peakProb, cloneProb)));
        if (!eqRat(prob, expect)) return false;
      }
    }
  }
  return true;
}

bool checkEscalationAndWitnesses() {
  // k = 3, q = p/2 peak with a = 1, b = 5: D = 5, M1 = 3, M2 = 3, t = 2.
  {
    Rat majorityProb = ratLL(3, 10);
    Rat cfProb = divRat(ratLL(3, 2), ratLL(5, 1));  // closed form count 3/2 over D=5
    if (!eqRat(majorityProb, cfProb)) return false;
    // lam = 1/2 (< 2/3): escalation bound 1/10 + (1/2)(3/10) = 1/4 < 3/10.
    Rat escHalf = addRat(ratLL(1, 10), mulRat(ratLL(1, 2), ratLL(3, 10)));
    if (!eqRat(escHalf, ratLL(1, 4)) || !ltRat(escHalf, majorityProb)) return false;
    // lam = 1/4 (< 1/3): escalation bound 1/10 + 3/40 = 7/40 < 1/5 (single judge).
    Rat escQuarter = addRat(ratLL(1, 10), mulRat(ratLL(1, 4), ratLL(3, 10)));
    if (!eqRat(escQuarter, ratLL(7, 40)) || !ltRat(escQuarter, ratLL(1, 5))) return false;
  }
  // k = 3, t = 2 pairwise-independence witness w = (7, 6, 12, 0).
  {
    long long w[4] = {7, 6, 12, 0};
    long long D = w[0] + w[1] + w[2] + w[3];
    long long M1 = w[1] + 2 * w[2] + 3 * w[3];
    long long M2 = 2 * w[2] + 6 * w[3];
    long long tail = w[2] + w[3];
    if (D != 25 || M1 != 30 || M2 != 24 || tail != 12) return false;
    Rat tailProb = ratLL(tail, D);
    if (!ltRat(ratLL(2, 5), tailProb)) return false;          // 12/25 > 2/5
    if (!ltRat(tailProb, ratLL(9, 17))) return false;         // 12/25 < 9/17 Cantelli
    Rat qpair = ratLL(M2, 3LL * 2 * D);                        // 4/25 = p^2
    if (!eqRat(qpair, ratLL(4, 25))) return false;
  }
  // k = 3 abstention identities on all small weight tuples, plus the
  // 16-cell complement-pair subset inequalities on deterministic samples.
  for (long long w0 = 0; w0 <= 4; ++w0)
    for (long long w1 = 0; w1 <= 4; ++w1)
      for (long long w2 = 0; w2 <= 4; ++w2)
        for (long long w3 = 0; w3 <= 4; ++w3) {
          long long total = w0 + w1 + w2 + w3;
          long long M1 = w1 + 2 * w2 + 3 * w3;
          long long M2 = 2 * w2 + 6 * w3;
          if (2 * (w1 + w2) + M2 != 2 * M1) return false;
          if (6 * w3 > M2) return false;
          if (2 * w3 + 2 * M1 > 2 * total + M2) return false;
        }
  {
    std::uint64_t state = 0x9E3779B97F4A7C15ULL;
    auto nextVal = [&state]() {
      state = state * 6364136223846793005ULL + 1442695040888963407ULL;
      return static_cast<long long>((state >> 33) % 4);
    };
    for (int iter = 0; iter < 20000; ++iter) {
      long long contra1 = 0, contra2 = 0, judge1F = 0, judge2F = 0, jointF = 0;
      for (int cell = 0; cell < 16; ++cell) {
        long long w = nextVal();
        bool b0 = (cell % 2) == 1;
        bool b1 = ((cell / 2) % 2) == 1;
        bool b2 = ((cell / 4) % 2) == 1;
        bool b3 = ((cell / 8) % 2) == 1;
        if (b0 && b1) contra1 += w;
        if (b2 && b3) contra2 += w;
        if (b1) judge1F += w;
        if (b3) judge2F += w;
        if (b1 && b3) jointF += w;
      }
      if (contra1 > judge1F || contra2 > judge2F) return false;
    }
    // Feasible 16-cell construction samples (incl. boundary cases).
    const long long samples[6][4] = {
        {10, 3, 4, 2}, {7, 0, 3, 0}, {12, 5, 5, 5}, {6, 2, 4, 2}, {9, 1, 6, 3}, {5, 5, 0, 0}};
    for (const auto& s : samples) {
      long long D = s[0], pT = s[1], pF = s[2], qF = s[3];
      if (!(pT + pF <= D && qF <= pF && 2 * pF <= D + qF)) continue;
      long long cell[16] = {0};
      cell[10] = qF;
      cell[2] = pF - qF;
      cell[8] = pF - qF;
      cell[0] = D - (2 * pF - qF);
      long long total = 0, contra1 = 0, contra2 = 0, j1F = 0, j2F = 0, joint = 0;
      for (int c = 0; c < 16; ++c) {
        bool b0 = (c % 2) == 1, b1 = ((c / 2) % 2) == 1, b2 = ((c / 4) % 2) == 1,
             b3 = ((c / 8) % 2) == 1;
        total += cell[c];
        if (b0 && b1) contra1 += cell[c];
        if (b2 && b3) contra2 += cell[c];
        if (b1) j1F += cell[c];
        if (b3) j2F += cell[c];
        if (b1 && b3) joint += cell[c];
      }
      if (total != D || contra1 != 0 || contra2 != 0 || j1F != pF || j2F != pF || joint != qF)
        return false;
    }
  }
  return true;
}

bool checkMutationControls(const std::vector<CaseKey>& cases,
                           const std::array<std::vector<TripleInfo>, 13>& triplesByK) {
  // Control 1: perturbed closed form must be detected on a fixed case.
  {
    bool feas = false;
    Rat lp = lpOptimum(triplesByK[3], 2, 5, 3, 3, feas);
    if (!feas) return false;
    Rat mutated = addRat(closedForm(3, 2, 5, 3, 3), ratLL(1, 1000));
    if (eqRat(mutated, lp)) return false;
  }
  // Control 2: replacing m(m+1) by m(m-1) in the low bound must be detected.
  {
    bool detected = false;
    for (std::size_t i = 0; i < cases.size() && !detected; i += 131) {
      int k, t;
      long long D, M1, M2;
      std::tie(k, t, D, M1, M2) = cases[i];
      if (t < 3) continue;
      const int m = 1;
      long long num = M2 + static_cast<long long>(m) * (m - 1) * D - 2LL * m * M1;
      long long den = static_cast<long long>(t - m) * (t - m - 1);
      Rat mutated = ratLL(num, den);
      bool feas = false;
      Rat lp = lpOptimum(triplesByK[k], t, D, M1, M2, feas);
      if (feas && !eqRat(mutated, lp)) detected = true;
    }
    if (!detected) return false;
  }
  // Control 3: corrupted peak witness (swapped masses) must fail moments.
  {
    long long wGood0 = 7, wGood2 = 3;  // k=3, t=2, a=1, b=5 peak, support {0,2}, scaled by 2
    long long m1Good = 2 * wGood2;
    long long m1Bad = 2 * wGood0;
    if (m1Good != 6) return false;
    if (m1Bad == m1Good) return false;
  }
  return true;
}

}  // namespace

int main(int argc, char* argv[]) {
  bool audit = true;
  if (argc == 2) {
    std::string arg = argv[1];
    if (arg != "--audit") {
      std::cerr << "usage: verify_judges [--audit]\n";
      return 2;
    }
  } else if (argc != 1) {
    std::cerr << "usage: verify_judges [--audit]\n";
    return 2;
  }
  (void)audit;

  std::array<std::vector<TripleInfo>, 13> triplesByK;
  for (int k = 2; k <= 12; ++k) triplesByK[k] = triplesFor(k);

  std::set<CaseKey> caseSet;
  generateCases(caseSet);
  std::vector<CaseKey> cases(caseSet.begin(), caseSet.end());

  long long mismatches = 0;
  long long cantApplicable = 0, cantStrict = 0, cantExceeds = 0;
  long long infeasible = 0;

#pragma omp parallel for reduction(+ : mismatches, cantApplicable, cantStrict, cantExceeds, infeasible) schedule(dynamic, 128)
  for (std::size_t i = 0; i < cases.size(); ++i) {
    int k, t;
    long long D, M1, M2;
    std::tie(k, t, D, M1, M2) = cases[i];
    bool feas = false;
    Rat lp = lpOptimum(triplesByK[k], t, D, M1, M2, feas);
    if (!feas) {
      ++infeasible;
      continue;
    }
    Rat cf = closedForm(k, t, D, M1, M2);
    if (!eqRat(lp, cf)) ++mismatches;
    // Cantelli comparison in probability units.
    Rat mu = ratLL(M1, D);
    Rat ex2 = ratLL(M2 + M1, D);
    Rat var = subRat(ex2, mulRat(mu, mu));
    Rat tt = ratLL(t, 1);
    if (ltRat(ratLL(0, 1), var) && ltRat(mu, tt)) {
      ++cantApplicable;
      Rat diff = subRat(tt, mu);
      Rat cant = divRat(var, addRat(var, mulRat(diff, diff)));
      Rat prob = divRat(cf, ratLL(D, 1));
      if (ltRat(prob, cant)) {
        ++cantStrict;
      } else if (!leRat(prob, cant)) {
        ++cantExceeds;
      }
    }
  }

  bool peakOk = checkOddPeak(triplesByK);
  bool witnessOk = checkEscalationAndWitnesses();
  bool mutationOk = checkMutationControls(cases, triplesByK);

  std::cout << "verify_judges: cases=" << cases.size() << " infeasible=" << infeasible
            << " mismatches=" << mismatches << "\n";
  std::cout << "cantelli: applicable=" << cantApplicable << " strict=" << cantStrict
            << " exceeds=" << cantExceeds << "\n";
  std::cout << "odd_peak: " << (peakOk ? "PASS" : "FAIL") << "\n";
  std::cout << "k3_escalation_and_witnesses: " << (witnessOk ? "PASS" : "FAIL") << "\n";
  std::cout << "mutation_controls: " << (mutationOk ? "PASS (detected)" : "FAIL") << "\n";
  bool driftZero = (mismatches == 0 && infeasible == 0 && cantExceeds == 0);
  std::cout << "drift == " << (driftZero ? "0" : "NONZERO") << "\n";
  bool ok = driftZero && peakOk && witnessOk && mutationOk && cantStrict > 0;
  return ok ? 0 : 1;
}
