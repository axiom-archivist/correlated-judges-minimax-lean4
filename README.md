# Exact Discrete Moment-LP Minimax Bounds for Correlated Multi-Agent Judges

Author: Yassir Essai <yassirarchivist@proton.me> | License: MIT |
Toolchain: `leanprover/lean4:v4.35.0` | Dependencies: **ZERO-Mathlib**
(pure `Nat`/`Fin` from Lean core only; Lean `module` system with
`module` + `@[expose] public section` in every `.lean` file).

Theorems 1-3 (discrete_moment_upper_low_corr, discrete_moment_upper_high_corr, discrete_moment_exact_tightness) hold universally for arbitrary finite nonnegative integer-valued distributions on {0, ..., k} (general discrete moment scope). Theorems 4-5 (nonmonotonic_majority_correlation_peak and three_judge_abstention_and_consistency_floor) apply to exchangeable correlated binary judge panels and claim-complement pairs.

## Notation (as formalized in `CorrelatedJudges/Challenge.lean`)

A discrete error-count distribution on {0, ..., k} is a weight function
`w : Fin (k + 1) -> Nat`. All sums are `Nat` sums over `j = 0, ..., k`
(implemented as `sumRange` over the extension of `w` by zero, `weightNat`):

- `totalMass k w = sum_j w j` — total mass `D`
- `moment1 k w = sum_j j * w j` — first moment `M1`
- `moment2 k w = sum_j j * (j - 1) * w j` — second factorial moment `M2`
- `tailMass k t w = sum_{j >= t} w j` — tail mass above threshold `t`

Working with these denominator-cleared integer moments avoids all rational
division. For a panel of `k` exchangeable binary judges with single-judge
error rate `p` and pairwise joint error rate `q`, one has
`M1 / D = k * p` and `M2 / D = k * (k - 1) * q`.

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

## Informal proof constructions (not part of the compared statements)

- **Theorems 1-2** are pointwise inequalities: for Theorem 1 the slack at
  `j < t` is `(j - m) * (j - m - 1)` and at `j >= t` it is
  `(j - t) * (2 * (t - m) + (j - t) - 1)`; for Theorem 2 the slack at
  `j >= t` is `(j - t) * (k - j)` and at `j < t` it is nonnegativity after
  `j * (j - 1) <= (t + k - 1) * j`. Summing the pointwise bounds against
  `w j >= 0` gives both theorems for every `w`.
- **Theorem 3(a)** uses support `{m, m + 1, t}`. With
  `s = t - m`, `a = s * (s - 1)`, the scaled weights are
  `(s - 1) * (M2 + t * (m + 1) * D - (t + m) * M1)`,
  `s * ((t + m - 1) * M1 - M2 - t * m * D)`, and
  `M2 + m * (m + 1) * D - 2 * m * M1`; the three hypotheses are exactly
  their nonnegativity. **Theorem 3(b)** uses support `{0, t, k}` with
  scaled weights `(k - t) * (M2 + t * k * D - (t + k - 1) * M1)`,
  `k * ((k - 1) * M1 - M2)`, and `t * (M2 - (t - 1) * M1)`, scaled by
  `b = t * k * (k - t)`.
- **Theorem 4(a)** uses support `{0, r + 1}` at the `q = p / 2` peak
  (`2 * a < b` is exactly `k * a <= b * (r + 1)`, so the weight at 0 is
  nonnegative). The final clause is the Theorem-2 ceiling on the
  perfect-clone line `M2 = (k - 1) * M1`, where it collapses to the
  single-judge rate `a / b`.
- **Theorem 5(a)** at the `k = 3`, `q = p / 2` peak (`M2 = M1`) uses
  `2 * (w 1 + w 2) = M1` and `6 * w 3 <= M1`: the escalation bound
  `w 3 + lambda * (w 1 + w 2)` is then strictly below the majority bound
  `M1 / 2` when `3 * lamNum < 2 * lamDen` and strictly below the
  single-judge bound `M1 / 3` when `3 * lamNum < lamDen`
  (cross-multiplied in the statement). Attainment is at `(0, 3, 0, 1)`.
- **Theorem 5(b)** indexes the 16 cells by bits of `j`: bit 0 = judge 1
  accepts the claim, bit 1 = judge 1 accepts the complement, bit 2 =
  judge 2 accepts the claim, bit 3 = judge 2 accepts the complement.
  `contra1Mass`/`contra2Mass` sum the double-accept cells of each judge;
  `judge1FalseMass`/`judge2FalseMass` sum the cells where that judge
  accepts the complement; `jointFalseMass` sums the cells where both
  judges accept the complement. The construction puts `qF` on cell 10,
  `pF - qF` on cells 2 and 8, and the remaining mass on cell 0, giving
  zero contradictions and full joint false agreement `qF`.

## Relationship to classical bounds and prior work

The one-sided Cantelli bound `Var / (Var + (t - mu)^2)` and the classical
Markov-Stieltjes moment bounds are continuous-relaxation bounds for the
same first two moments. Theorems 1-2 are the exact discrete analogues on
{0, ..., k}; minimizing over them gives the exact LP optimum (verified
independently by the dual verifiers below), which is never weaker than
the applicable Cantelli bound and is usually strictly smaller. Theorem 3
is the primal attainment (principal-representation) content in the two
interior moment regimes.

- arXiv:2605.29800, "Nine Judges, Two Effective Votes" (May 2026):
  correlated judge panels. Theorems 4-5 formalize the exact discrete
  second-moment minimax values for such panels.
- arXiv:2611.38906, Gorbett, Shaham, and Jana (2026): label-free
  consistency checks for binary judges on claim-complement pairs.
  Theorem 5(b) formalizes the blindspot in that setting: zero
  double-accept contradictions are compatible with full joint false
  agreement.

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

`verifiers/verify_judges.cpp` enumerates exact three-point LP vertices
over `k = 2..12` and dense rational moment grids, checks the closed form
against the true LP optimum, the Cantelli comparison, the odd-`k` peak
and its linear decrease, the `k = 3` escalation thresholds, and negative
mutation controls. `verifiers/verify_judges_py.py` independently
cross-checks the same witnesses and bounds with `fractions.Fraction`.

## Layout

- `CorrelatedJudges/Challenge.lean` — pure-data definitions and the five
  compared theorem targets (`:= by sorry`).
- `CorrelatedJudges/Solution.lean` — identical definitions and statements,
  proved with zero Mathlib and no `sorry`.
- `CorrelatedJudges.lean` — library root re-exporting the solution.
- `comparator.json`, `formalization.yaml` (Palomar v0.4), `SUMMARY.md`,
  `SHA256SUMS`, `verifiers/`.
