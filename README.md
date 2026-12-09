# Exact Discrete Moment-LP Minimax Bounds for Correlated Multi-Agent Judges

Author: Yassir Essai <yassirarchivist@proton.me> | License: MIT |
Toolchain: `leanprover/lean4:v4.35.0` | Dependencies: **ZERO-Mathlib**
(pure `Nat`/`Fin` from Lean core only; Lean `module` system with
`module` + `@[expose] public section` in every `.lean` file).

Scope: Exactly five compared theorems (`comparator.json` `theorem_names`), no
more and no less. (1) `discrete_moment_upper_low_corr`: for all `k t m : Nat`
with `2 <= k`, `2 <= t`, `t <= k`, `m <= t - 2`, and all
`w : Fin (k + 1) -> Nat`,
`(t - m) * (t - m - 1) * tailMass k t w + 2 * m * moment1 k w <=
moment2 k w + m * (m + 1) * totalMass k w`. (2)
`discrete_moment_upper_high_corr`: for all `k t : Nat` with `2 <= k`,
`1 <= t <= k`, and all `w : Fin (k + 1) -> Nat`,
`t * k * tailMass k t w + moment2 k w <= (t + k - 1) * moment1 k w`. (3)
`discrete_moment_exact_tightness`: the conjunction of the low-regime
attainment statement (for all `k t m D M1 M2 : Nat` with `2 <= k`, `2 <= t`,
`t <= k`, `m <= t - 2` and hypotheses `2 * m * M1 <= M2 + m * (m + 1) * D`,
`M2 + t * m * D <= (t + m - 1) * M1`, `(t + m) * M1 <= M2 + t * (m + 1) * D`,
there exists `w : Fin (k + 1) -> Nat` with `totalMass`, `moment1`, `moment2`
scaled by `(t - m) * (t - m - 1)` and equality in (1)) and the high-regime
attainment statement (for all `k t D M1 M2 : Nat` with `2 <= k`, `1 <= t < k`
and hypotheses `(t - 1) * M1 <= M2`, `M2 <= (k - 1) * M1`,
`(t + k - 1) * M1 <= M2 + t * k * D`, there exists `w` with moments scaled by
`t * k * (k - t)` and equality in (2)), verbatim in `Challenge.lean`. (4)
`nonmonotonic_majority_correlation_peak`: for all `r a b : Nat` with
`1 <= r`, `0 < 2 * a`, `2 * a < b`, there exists
`w : Fin (2 * r + 1 + 1) -> Nat` with `totalMass (2 * r + 1) w = b * (r + 1)`,
`moment1 (2 * r + 1) w = (2 * r + 1) * a * (r + 1)`,
`moment2 (2 * r + 1) w = (2 * r + 1) * r * a * (r + 1)`,
`tailMass (2 * r + 1) (r + 1) w = (2 * r + 1) * a`, the strict inequality
`a * totalMass (2 * r + 1) w < b * tailMass (2 * r + 1) (r + 1) w`, and the
stated ceiling for every `u` with `moment2 (2 * r + 1) u = (2 * r) * M1'` and
`M1' * b = (2 * r + 1) * a * D'`; and separately the concrete `Fin 4` witness
with `totalMass 3 w = 25`, `moment1 3 w = 30`, `moment2 3 w = 24`,
`tailMass 3 2 w = 12`. (5) `three_judge_abstention_and_consistency_floor`:
the six conjuncts verbatim in `Challenge.lean`: (a) three
identities/inequalities for all `w : Fin 4 -> Nat`; (b) and (c) the two
abstention bounds for all `lamNum lamDen : Nat` and all `w : Fin 4 -> Nat`
with `moment2 3 w = moment1 3 w` and `0 < moment1 3 w`, under
`3 * lamNum < 2 * lamDen` and `3 * lamNum < lamDen` respectively;
(d) a concrete `Fin 4` witness with `w 3 = 1` and
`moment1 3 w = moment2 3 w = 6`; (e) `contra1Mass w <= judge1FalseMass w` and
`contra2Mass w <= judge2FalseMass w` for all `w : Fin 16 -> Nat`; (f) for all
`D pT pF qF : Nat` with `pT + pF <= D`, `qF <= pF`, `2 * pF - D <= qF`, a
`w : Fin 16 -> Nat` with `totalMass 15 w = D`, `contra1Mass w = 0`,
`contra2Mass w = 0`, `judge1FalseMass w = pF`, `judge2FalseMass w = pF`, and
`jointFalseMass w = qF`. Definitions are exactly those in `Challenge.lean`.
Only these denominator-cleared discrete `Nat` statements are formalized and
claimed. No continuous, asymptotic, empirical, simulation-based, or
probability-space claim of any cited source is formalized or claimed, and no
comparison with the Cantelli bound and no closed-form-equals-LP-optimum
statement is among the compared theorems.

## Notation (as formalized in `CorrelatedJudges/Challenge.lean`)

A discrete error-count distribution on {0, ..., k} is a weight function
`w : Fin (k + 1) -> Nat`. All sums are `Nat` sums over `j = 0, ..., k`
(implemented as `sumRange` over the extension of `w` by zero, `weightNat`):

- `totalMass k w = sum_j w j` — total mass `D`
- `moment1 k w = sum_j j * w j` — first moment `M1`
- `moment2 k w = sum_j j * (j - 1) * w j` — second factorial moment `M2`
- `tailMass k t w = sum_{j >= t} w j` — tail mass above threshold `t`

Working with these denominator-cleared integer moments avoids all rational
division. Interpretive reading only (not a Lean hypothesis): for a panel of
`k` exchangeable binary judges with single-judge error rate `p` and pairwise
joint error rate `q`, one has `M1 / D = k * p` and
`M2 / D = k * (k - 1) * q`. Theorems 1-3 quantify over arbitrary
`w : Fin (k + 1) -> Nat` with no probability space and no exchangeability
hypothesis; Theorems 4-5 specialize only through the parameters and indices
in their verbatim types below.

For the `Fin 16` statement (Theorem 5(e)-(f)), the definitions in
`Challenge.lean` index a cell `j` by bits: bit 0 (value 1) = judge 1 accepts
the claim, bit 1 (value 2) = judge 1 accepts the complement, bit 2
(value 4) = judge 2 accepts the claim, bit 3 (value 8) = judge 2 accepts the
complement. Thus `contra1Mass` sums cells with bits 0 and 1 both set,
`contra2Mass` sums cells with bits 2 and 3 both set, `judge1FalseMass` sums
cells with bit 1 set, `judge2FalseMass` sums cells with bit 3 set, and
`jointFalseMass` sums cells with bits 1 and 3 both set.

## Compared theorems (verbatim types from `CorrelatedJudges/Challenge.lean`)

```lean
theorem discrete_moment_upper_low_corr (k t m : Nat) (hk : 2 ≤ k) (ht : 2 ≤ t)
    (htk : t ≤ k) (hm : m ≤ t - 2) (w : Fin (k + 1) -> Nat) :
    (t - m) * (t - m - 1) * tailMass k t w + 2 * m * moment1 k w ≤
      moment2 k w + m * (m + 1) * totalMass k w
```

```lean
theorem discrete_moment_upper_high_corr (k t : Nat) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (htk : t ≤ k) (w : Fin (k + 1) -> Nat) :
    t * k * tailMass k t w + moment2 k w ≤ (t + k - 1) * moment1 k w
```

```lean
theorem discrete_moment_exact_tightness :
    (∀ (k t m D M1 M2 : Nat), 2 ≤ k → 2 ≤ t → t ≤ k → m ≤ t - 2 →
      2 * m * M1 ≤ M2 + m * (m + 1) * D →
      M2 + t * m * D ≤ (t + m - 1) * M1 →
      (t + m) * M1 ≤ M2 + t * (m + 1) * D →
      ∃ w : Fin (k + 1) -> Nat,
        totalMass k w = (t - m) * (t - m - 1) * D ∧
        moment1 k w = (t - m) * (t - m - 1) * M1 ∧
        moment2 k w = (t - m) * (t - m - 1) * M2 ∧
        (t - m) * (t - m - 1) * tailMass k t w + 2 * m * moment1 k w =
          moment2 k w + m * (m + 1) * totalMass k w) ∧
    (∀ (k t D M1 M2 : Nat), 2 ≤ k → 1 ≤ t → t < k →
      (t - 1) * M1 ≤ M2 → M2 ≤ (k - 1) * M1 →
      (t + k - 1) * M1 ≤ M2 + t * k * D →
      ∃ w : Fin (k + 1) -> Nat,
        totalMass k w = t * k * (k - t) * D ∧
        moment1 k w = t * k * (k - t) * M1 ∧
        moment2 k w = t * k * (k - t) * M2 ∧
        t * k * tailMass k t w + moment2 k w =
          (t + k - 1) * moment1 k w)
```

```lean
theorem nonmonotonic_majority_correlation_peak :
    (∀ (r a b : Nat), 1 ≤ r → 0 < 2 * a → 2 * a < b →
      ∃ w : Fin (2 * r + 1 + 1) -> Nat,
        totalMass (2 * r + 1) w = b * (r + 1) ∧
        moment1 (2 * r + 1) w = (2 * r + 1) * a * (r + 1) ∧
        moment2 (2 * r + 1) w = (2 * r + 1) * r * a * (r + 1) ∧
        tailMass (2 * r + 1) (r + 1) w = (2 * r + 1) * a ∧
        a * totalMass (2 * r + 1) w < b * tailMass (2 * r + 1) (r + 1) w ∧
        ∀ (u : Fin (2 * r + 1 + 1) -> Nat) (D' M1' : Nat),
          totalMass (2 * r + 1) u = D' → moment1 (2 * r + 1) u = M1' →
          moment2 (2 * r + 1) u = (2 * r) * M1' →
          M1' * b = (2 * r + 1) * a * D' →
          tailMass (2 * r + 1) (r + 1) u * b ≤ a * D') ∧
    (∃ w : Fin 4 -> Nat,
      totalMass 3 w = 25 ∧ moment1 3 w = 30 ∧ moment2 3 w = 24 ∧
      tailMass 3 2 w = 12 ∧ 12 * 17 < 9 * 25 ∧ 2 * 5 < 12)
```

```lean
theorem three_judge_abstention_and_consistency_floor :
    (∀ w : Fin 4 -> Nat,
      2 * (w 1 + w 2) + moment2 3 w = 2 * moment1 3 w ∧
      6 * w 3 ≤ moment2 3 w ∧
      2 * w 3 + 2 * moment1 3 w ≤ 2 * totalMass 3 w + moment2 3 w) ∧
    (∀ (lamNum lamDen : Nat) (w : Fin 4 -> Nat),
      moment2 3 w = moment1 3 w → 0 < moment1 3 w → 3 * lamNum < 2 * lamDen →
      2 * (lamDen * w 3 + lamNum * (w 1 + w 2)) < lamDen * moment1 3 w) ∧
    (∀ (lamNum lamDen : Nat) (w : Fin 4 -> Nat),
      moment2 3 w = moment1 3 w → 0 < moment1 3 w → 3 * lamNum < lamDen →
      3 * (lamDen * w 3 + lamNum * (w 1 + w 2)) < lamDen * moment1 3 w) ∧
    (∃ w : Fin 4 -> Nat,
      w 3 = 1 ∧ moment1 3 w = 6 ∧ moment2 3 w = 6 ∧ 6 * w 3 = moment2 3 w) ∧
    (∀ w : Fin 16 -> Nat,
      contra1Mass w ≤ judge1FalseMass w ∧ contra2Mass w ≤ judge2FalseMass w) ∧
    (∀ (D pT pF qF : Nat), pT + pF ≤ D → qF ≤ pF → 2 * pF - D ≤ qF →
      ∃ w : Fin 16 -> Nat,
        totalMass 15 w = D ∧ contra1Mass w = 0 ∧ contra2Mass w = 0 ∧
        judge1FalseMass w = pF ∧ judge2FalseMass w = pF ∧
        jointFalseMass w = qF)
```

In `Challenge.lean` each declaration above is proved by `:= by sorry`;
in `CorrelatedJudges/Solution.lean` the same statements are proved with
zero `sorry`, zero `native_decide`, and no axioms beyond
`propext`, `Quot.sound`, `Classical.choice` (checked by the real
`leanprover/comparator` and by `lake env lean --trust=0`).

## Cited sources: exact claims and scope separation (offline-readable)

Both arXiv sources below are **background only** (`type: background`,
`relationship: other` in `formalization.yaml`, original mode). Their exact
empirical/continuous claims are stated here so an offline reviewer needs no
external lookup to see what is *not* claimed; the only claimed statements in
this repository are the five verbatim Lean types above.

### arXiv:2605.29800v1 — Kohli (28 May 2026)

"Nine Judges, Two Effective Votes: Correlated Errors Undermine LLM Evaluation
Panels", Guneet Kohli. Exact model there: a panel of `k = 9` LLM judges from
7 families on 1,000 entropy-stratified-sampled items (ChaosNLI-MNLI primary;
ChaosNLI-SNLI and ChaosNLI-AlphaNLI replications; RewardBench
pairwise-preference robustness), gold label = majority of 100 human
annotators. For judge `j`, binary error vector `e_j in {0,1}^1000`
(1 iff the judge disagrees with gold); `phi_{jk}` = pairwise phi coefficient
(Pearson correlation of binary error vectors) over all `C(9,2) = 36` pairs;
Kish `n_eff = k / (1 + (k - 1) * phi_bar)` with `phi_bar` the mean pairwise
phi; eigenvalue alternative `n_eff = k / lambda_max` of the phi correlation
matrix; Condorcet null model: per-judge per-difficulty-bin
(human-entropy terciles) 3x3 confusion matrices
`P(yhat = c' | y = c, j)`, 10,000 independent Monte Carlo simulations per
item, Condorcet gap = predicted-independent minus actual majority-vote
accuracy. Headline empirical results there: `n_eff = 2.18`,
95% CI `[2.07, 2.31]` on MNLI (`phi_bar = 0.391`; eigenvalue estimate 2.16),
weighted Condorcet gap `22.0pp [19.5, 24.1]`, permutation `p < 10^-4`,
panel accuracy 72.0% vs best single judge 71.8%; scaling over subsets of
the 9 judges tracks `n_eff(k) = k / (1 + (k - 1) * 0.391)` with asymptote
`1 / phi_bar` approximately 2.6.

Separation: none of these empirical, simulation-based, Kish/Condorcet, or
accuracy claims is formalized, proved, or claimed here. Theorems 1-3 are
general discrete `Nat` moment bounds/attainments for arbitrary `w`;
Theorem 4 is the discrete odd-panel statement for all `1 <= r`,
`0 < 2 * a < b` (panel size `2 * r + 1`, threshold `r + 1`) plus the concrete
`Fin 4` witness; Theorem 5(a)-(d) is the discrete `k = 3` `Fin 4` statement.
No dataset, phi correlation, `n_eff`, or majority-vote accuracy quantity
appears in `Challenge.lean`.

### arXiv:2611.38906v2 — Gorbett, Shaham, Jana (4 Dec 2026)

"Decomposing and Detecting Shared Error Across Models", Matt Gorbett,
Sina Shaham, Suman Jana. Exact model there: two readers (each a model's
text output or a linear probe on its activations) judge fixed claims;
restricted to false claims, `E_i = 1` iff reader `i` accepts a false claim,
`p_i = P(E_i = 1)`, false agreement
`FA = P(E_1 = 1, E_2 = 1)
= p_1 * p_2 + rho * sqrt(p_1 * (1 - p_1)) * sqrt(p_2 * (1 - p_2))`
(Eq. 2, `rho` = Pearson correlation of `E_1, E_2`); Frechet bounds
`max(0, p_1 + p_2 - 1) <= FA <= min(p_1, p_2)` (Eq. 3); complement pairs
with exactly one member true, `A_i` = reader `i` accepts both members,
`F_i` = flip (accepts the false member, rejects the true member),
`FA = P(A_1,A_2) + P(A_1,F_2) + P(F_1,A_2) + P(F_1,F_2)` (Eq. 6),
consistency floor `CF = P(A_1,A_2) <= FA` (Eq. 7); Proposition 1: for every
truth assignment `FA` lies in `[CF, U]` with
`CF = (1/N) * #{a1 = abar1 = a2 = abar2 = 1}` and
`U = (1/N) * #{(a1 and a2) or (abar1 and abar2)}`, both endpoints attainable
(sharp); Corollary 2: the shared-flip rate `P(F_1,F_2)` is not identified
from unlabelled verdicts; risk `RFA = FA / U` with `CF / U <= RFA <= 1`
(Eq. 8). Empirical scope there: 15 open-weight models (1.7B-405B), five
datasets, 498 model-pair-dataset cells, acceptance threshold `tau = 0.5`.

Separation: Equations (2), (3), (6), (7), (8), Proposition 1, and
Corollary 2 as real/probability statements, and all empirical/probe/detector
results, are **not** formalized or claimed here. The related compared
content is only Theorem 5(e)-(f): for all `w : Fin 16 -> Nat`,
`contra1Mass w <= judge1FalseMass w` and
`contra2Mass w <= judge2FalseMass w` (with the bit-indexed definitions
above), and attainment of zero contradiction masses with
`judge1FalseMass w = judge2FalseMass w = pF` and `jointFalseMass w = qF`
under `pT + pF <= D`, `qF <= pF`, `2 * pF - D <= qF`. No probability space,
truth-assignment variable, reader, or probe appears in the Lean statements.

### Classical continuous bounds (background only)

One-sided Cantelli: for a real random variable `X` with mean `mu` and
variance `sigma^2`, `P(X - mu >= s) <= sigma^2 / (sigma^2 + s^2)` for
`s > 0`. Markov-Stieltjes moment bounds are cited only in the same
continuous-relaxation sense. No Cantelli comparison, and no statement that
a closed-form minimum over Theorems 1-2 equals a continuous LP optimum, is
among the five compared theorems or is claimed as a Lean theorem here. The
verifiers in `verifiers/` perform auxiliary finite-case audits only (see
below); they are not part of the compared statements.

## Verification (all must pass before push)

```sh
g++ -O3 -std=c++17 -fopenmp -Wall -Wextra -Werror verifiers/verify_judges.cpp -o /tmp/verify_judges
/tmp/verify_judges --audit            # drift == 0 (139400 cases)
python3 verifiers/verify_judges_py.py # drift == 0 (139400 cases, Fraction)
lake build CorrelatedJudges.Challenge CorrelatedJudges.Solution CorrelatedJudges
COMPARATOR_LANDRUN="$HOME/.local/bin/landrun" COMPARATOR_LEAN4EXPORT="$HOME/.local/bin/lean4export" lake env comparator comparator.json  # Your solution is okay!
lake env lean --trust=0 CorrelatedJudges/Solution.lean
sha256sum -c SHA256SUMS
```

`verifiers/verify_judges.cpp` and `verifiers/verify_judges_py.py` are two
independent finite-case audits (no shared code): each enumerates exact
cases over `k = 2..12` and dense rational moment grids, checks the discrete
bounds and witnesses of Theorems 1-5 on those finitely many cases, and runs
negative mutation controls, requiring `drift == 0`. These audits are
auxiliary checks of finitely many instances; they are not Lean theorems and
prove no all-parameters statement beyond the five compared types above.

## Layout

- `CorrelatedJudges/Challenge.lean` — pure-data definitions and the five
  compared theorem targets (`:= by sorry`).
- `CorrelatedJudges/Solution.lean` — identical definitions and statements,
  proved with zero Mathlib and no `sorry`.
- `CorrelatedJudges.lean` — library root re-exporting the solution.
- `comparator.json`, `formalization.yaml` (Palomar v0.4), `SUMMARY.md`,
  `SHA256SUMS`, `verifiers/`.
