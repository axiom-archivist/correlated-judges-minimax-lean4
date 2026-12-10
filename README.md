# Minimax Selective-Oversight Games for Correlated Binary Judge Panels: Exact Saddle-Point Duality, Sharp 9/7 Price of Determinism, and General Odd-Panel Randomization Separation

Author: Yassir Essai <yassirarchivist@proton.me> | License: MIT |
Toolchain: `leanprover/lean4:v4.35.0` | Dependencies: **ZERO-Mathlib**
(pure `Nat`/`Int`/`Fin` from Lean core only; Lean `module` system with
`module` + `@[expose] public section` in every `.lean` file).

Scope: Exactly six compared theorems (`comparator.json` `theorem_names`),
no more and no less, stated verbatim below and in
`CorrelatedJudges/Challenge.lean`. Theorem 1
(`boros_prekopa_two_moment_upper_tail_sharp`) partially formalizes
Boros & Prekopa (1989) (specifically the discrete two-moment upper-tail
inequalities for P(at least r) and conditional equality characterizations
for feasible distributions already supported on `{u, u+1, r}` or
`{0, r, n}`; exact-r bounds, lower bounds, and existence of an attaining
distribution for every feasible moment triple are not formalized; full
citation and notation mapping in the Sources section), whereas Theorems
2-6 are project-derived results extending this framework to the minimax
selective-oversight game defined by `scaledRisk`, with unknown novelty in
the prior literature (no exhaustive literature search is documented here).
Only the six exact `Int` statements below are formalized and claimed.

Reading of the definitions (the definitions themselves are in
`Challenge.lean`): a distribution is a weight function
`w : Fin (n + 1) -> Int` with every `w k >= 0`;
`totalMass w = sum_k w k` is the total mass `D`,
`momentS1 w = sum_k k * w k` and `momentS2 w = sum_k binom2 k * w k` with
`binom2 k = k * (k - 1) / 2` (exact `Int.ofNat`), and
`tailMass r w = sum_{k >= r} w k`. For an odd panel `n = 2*m + 1`, a
policy `(Q, a)` with `a : Fin (m + 1) -> Int` has common denominator
`Q > 0`; index `j` corresponds to majority-bloc size
`k = m + 1 + j` and complementary count `n - k = m - j`.
`scaledRisk Q a l L w` is the cleared-denominator expression
`sum_j [ L * a j * w(m+1+j) + l * (Q - a j) * (w(m+1+j) + w(m-j)) ]`
(in the let form of `Challenge.lean`). Explicit probability
normalization: for total mass `D > 0` write `P_k = w(k) / D`, so
`sum_k P_k = 1`, with normalized first moment `S1 / D` and normalized
second binomial moment `S2 / D`. Then `scaledRisk Q a l L w / (Q * L)` is
the total unnormalized weighted loss in units of `L`
(`sum_j [(a_j/Q) * w(m+1+j) + (l/L) * (1 - a_j/Q) * (w(m+1+j) + w(m-j))]`,
which equals `D` times expected risk), whereas
`scaledRisk Q a l L w / (Q * L * D)` is the normalized expected risk in
probabilities `P_k = w(k) / D`
(`sum_j [(a_j/Q) * P_{m+1+j} + (l/L) * (1 - a_j/Q) * (P_{m+1+j} + P_{m-j})]`,
with `lambda = l / L`). For `n = 3` (`m = 1`), `Feasible3 D S1 S2`,
`val3Esc`, `val3Unam`, `val3Maj`, `val3Rand`, `V3Det` and `V3Minimax` are
the exact `Int` definitions in `Challenge.lean` (values scaled by `3*L`);
the normalized saddle value is `V3Minimax / (3 * L * D)` and the
normalized deterministic minimax value is `V3Det / (3 * L * D)`.

Exact distribution domain and rescaled witnesses (Theorems 2-4): the
exact saddle value `V3Minimax / (3 * L * D)`, the deterministic minimax
value `V3Det / (3 * L * D)`, the strict randomization criterion
`V3Minimax < V3Det`, and the sharp `9/7` price of determinism
(`7 * V3Det <= 9 * V3Minimax`) describe the rational
probability-distribution game over all `P in Delta_Q({0, 1, 2, 3})`
matching the normalized moments `(S1/D, S2/D)` (equivalently, nonnegative
integer weight vectors `w` with `IsFeasibleDist (K*D) (K*S1) (K*S2) w`
for arbitrary positive integer denominator scalings `K > 0`, normalized
as `P_k = w(k) / (K * D)`). Theorem 2's upper bound quantifies over all
`K > 0`, so dividing by `3 * Q * L * K * D` shows the chosen policy
`(Q, a)` caps normalized risk at `<= V3Minimax / (3 * L * D)` for every
rational probability distribution matching `(S1/D, S2/D)`. Theorem 2's
lower-bound witness `w*` has total mass `3 * L * D` (`K = 3 * L`), so
normalizing by `3 * L * D` gives a valid rational probability
distribution `P*_k = w*(k) / (3 * L * D)` with normalized moments
`(S1/D, S2/D)` forcing normalized risk `>= V3Minimax / (3 * L * D)`
against every valid policy `(Q, a)`. Theorem 3's deterministic upper
bound quantifies over all `K > 0`, so dividing by `3 * Q * L * K * D`
shows the chosen deterministic policy caps normalized risk at
`<= V3Det / (3 * L * D)` for every rational probability distribution
matching `(S1/D, S2/D)`. Theorem 3's deterministic lower-bound
witnesses have total mass `3 * D` (`K = 3`), so normalizing
by `3 * D` gives a valid rational probability distribution
`P_det(k) = w_det(k) / (3 * D)` with normalized moments `(S1/D, S2/D)`
forcing normalized risk `>= V3Det / (3 * L * D)` against each
deterministic policy. NO saddle-point, strict-separation, or `9/7`
claim is made for a fixed-mass integer-weight game restricted to
integer weights of fixed sum `D` (where fractional probabilities
requiring denominator `3 * D` or `3 * L * D` are excluded, e.g.
`(D, S1, S2, l, L) = (2, 2, 1, 1, 3)`).

## Compared theorems (verbatim types from `CorrelatedJudges/Challenge.lean`)

```lean
theorem boros_prekopa_two_moment_upper_tail_sharp :
    ∀ (n r : Nat) (D S1 S2 : Int) (w : Fin (n + 1) → Int), 1 ≤ r → r ≤ n →
      IsFeasibleDist D S1 S2 w →
      (2 ≤ r → binom2 r * tailMass r w ≤ S2) ∧
      ((r : Int) * tailMass r w ≤ S1) ∧
      (∀ u : Nat, u + 1 < r →
        (((r - u) * (r - u - 1) : Nat) : Int) * tailMass r w ≤
          2 * S2 - 2 * (u : Int) * S1 + (u : Int) * ((u : Int) + 1) * D) ∧
      ((((r * n) : Nat) : Int) * tailMass r w ≤
        (((n : Int) + (r : Int) - 1) * S1 - 2 * S2)) ∧
      (∀ u : Nat, u + 1 < r →
        (∀ k : Fin (n + 1), k.val ≠ u → k.val ≠ u + 1 → k.val ≠ r → w k = 0) →
        (((r - u) * (r - u - 1) : Nat) : Int) * tailMass r w =
          2 * S2 - 2 * (u : Int) * S1 + (u : Int) * ((u : Int) + 1) * D) ∧
      ((∀ k : Fin (n + 1), k.val ≠ 0 → k.val ≠ r → k.val ≠ n → w k = 0) →
        (((r * n) : Nat) : Int) * tailMass r w =
          (((n : Int) + (r : Int) - 1) * S1 - 2 * S2))
```

```lean
theorem three_judge_minimax_saddle_point :
    ∀ (D S1 S2 l L : Int), Feasible3 D S1 S2 → 0 < L → 0 ≤ l → l ≤ L →
      (∃ (Q : Int) (a : Fin 2 → Int), IsValidPolicy Q a ∧
        ∀ (K : Int), 0 < K → ∀ w : Fin 4 → Int,
          IsFeasibleDist (K * D) (K * S1) (K * S2) w →
            3 * scaledRisk Q a l L w ≤ Q * (K * V3Minimax D S1 S2 l L)) ∧
      (∃ w : Fin 4 → Int, IsFeasibleDist (3 * L * D) (3 * L * S1) (3 * L * S2) w ∧
        ∀ (Q : Int) (a : Fin 2 → Int), IsValidPolicy Q a →
          Q * (3 * L * V3Minimax D S1 S2 l L) ≤ 3 * scaledRisk Q a l L w)
```

```lean
theorem three_judge_randomization_separation_iff :
    ∀ (D S1 S2 l L : Int), Feasible3 D S1 S2 → 0 < L → 0 ≤ l → l ≤ L →
      (∃ (Q : Int) (a : Fin 2 → Int), IsDetPolicy Q a ∧
        ∀ (K : Int), 0 < K → ∀ w : Fin 4 → Int,
          IsFeasibleDist (K * D) (K * S1) (K * S2) w →
            3 * scaledRisk Q a l L w ≤ Q * (K * V3Det D S1 S2 l L)) ∧
      (∀ (Q : Int) (a : Fin 2 → Int), IsDetPolicy Q a →
        ∃ w : Fin 4 → Int, IsFeasibleDist (3 * D) (3 * S1) (3 * S2) w ∧
          Q * (3 * V3Det D S1 S2 l L) ≤ 3 * scaledRisk Q a l L w) ∧
      (V3Minimax D S1 S2 l L < V3Det D S1 S2 l L ↔
        L * max 0 (2 * S2 - S1) < L * S2 - l * (S1 - S2) ∧
        L * S2 - l * (S1 - S2) <
          min (L * min S2 (3 * (D - S1 + S2))) (3 * l * (D - S1 + S2)))
```

```lean
theorem three_judge_price_of_determinism_exact :
    (∀ (D S1 S2 l L : Int), Feasible3 D S1 S2 → 0 < L → 0 ≤ l → l ≤ L →
      7 * V3Det D S1 S2 l L ≤ 9 * V3Minimax D S1 S2 l L) ∧
    (∃ (D S1 S2 l L : Int), Feasible3 D S1 S2 ∧ 0 < L ∧ 0 ≤ l ∧ l ≤ L ∧
      0 < V3Minimax D S1 S2 l L ∧
      7 * V3Det D S1 S2 l L = 9 * V3Minimax D S1 S2 l L)
```

```lean
theorem odd_panel_quadratic_randomized_oversight_bound :
    ∀ (m : Nat) (l L : Int) (w : Fin (2 * m + 2) → Int), 1 ≤ m → 0 < L → 0 ≤ l → l ≤ L →
      (∀ k, 0 ≤ w k) →
      IsValidPolicy (((2 * m + 1) * (2 * m) : Nat) : Int)
        (fun j : Fin (m + 1) => (((m + 1 + j.val) * (m + j.val) : Nat) : Int)) ∧
      ((m + 1 : Nat) : Int) *
          scaledRisk (((2 * m + 1) * (2 * m) : Nat) : Int)
            (fun j : Fin (m + 1) => (((m + 1 + j.val) * (m + j.val) : Nat) : Int)) l L w ≤
        ((m + 1 : Nat) : Int) * L * (2 * momentS2 w) +
          l * (((3 * m + 1) : Nat) : Int) *
            (((2 * m : Nat) : Int) * momentS1 w - 2 * momentS2 w)
```

```lean
theorem odd_panel_universal_randomization_separation :
    ∀ m : Nat, 1 ≤ m →
      (∀ (Q : Int) (a : Fin (m + 1) → Int), IsDetPolicy Q a →
        ∃ w : Fin (2 * m + 2) → Int,
          IsFeasibleDist (((2 * m + 1) * (2 * m + 1) : Nat) : Int)
              (((m + 1) * (2 * m + 1) * (2 * m) : Nat) : Int)
              (((m * m) * (m + 1) * (2 * m + 1) : Nat) : Int) w ∧
          Q * (((2 * m : Nat) : Int) * (((2 * m + 1) * (2 * m + 1) : Nat) : Int)) ≤
            scaledRisk Q a ((2 * m : Nat) : Int) ((2 * m + 1 : Nat) : Int) w) ∧
      IsValidPolicy (((2 * m + 1) * (2 * m) : Nat) : Int)
        (fun j : Fin (m + 1) => (((m + 1 + j.val) * (m + j.val) : Nat) : Int)) ∧
      (∀ w : Fin (2 * m + 2) → Int,
        IsFeasibleDist (((2 * m + 1) * (2 * m + 1) : Nat) : Int)
            (((m + 1) * (2 * m + 1) * (2 * m) : Nat) : Int)
            (((m * m) * (m + 1) * (2 * m + 1) : Nat) : Int) w →
        2 * (((2 * m + 1) * (2 * m + 1) : Nat) : Int) *
            scaledRisk (((2 * m + 1) * (2 * m) : Nat) : Int)
              (fun j : Fin (m + 1) => (((m + 1 + j.val) * (m + j.val) : Nat) : Int))
              ((2 * m : Nat) : Int) ((2 * m + 1 : Nat) : Int) w ≤
          (8 * (m : Int) * (m : Int) + 5 * (m : Int) + 1) *
            (((2 * m + 1) * (2 * m) : Nat) : Int) *
            (((2 * m : Nat) : Int) * (((2 * m + 1) * (2 * m + 1) : Nat) : Int))) ∧
      (8 * (m : Int) * (m : Int) + 5 * (m : Int) + 1 <
        2 * (((2 * m + 1) * (2 * m + 1) : Nat) : Int))
```

In `Challenge.lean` each declaration above ends `:= by sorry`; in
`CorrelatedJudges/Solution.lean` the same statements are proved with
zero `sorry`, zero `native_decide`, and no axioms beyond `propext`,
`Quot.sound`, `Classical.choice`.

## Cited sources: exact claims and scope separation (offline-readable)

### Endre Boros and Andras Prekopa (1989)

Endre Boros and Andras Prekopa (1989), "Closed Form Two-Sided Bounds for
Probabilities That at Least r and Exactly r out of n Events Occur",
Mathematics of Operations Research 14(2): 317-342,
DOI: 10.1287/moor.14.2.317.

Notation mapping: for total mass `D > 0`, first moment
`S1(w) = sum_k k * w(k)` and second binomial moment
`S2(w) = sum_k binom2(k) * w(k)` (with `binom2(k) = k * (k - 1) / 2`),
Boros & Prekopa's first two binomial moments are `S1 / D` and `S2 / D`
(equivalently `M1 / D` and `M2 / (2D)` in the earlier v1 notation of this
repository, where `M2 = sum_k k * (k - 1) * w(k) = 2 * S2(w)`).

Theorem 1 above partially formalizes Boros & Prekopa (1989)
(specifically the discrete two-moment upper-tail inequalities for
P(at least r) and conditional equality characterizations for feasible
distributions already supported on `{u, u+1, r}` or `{0, r, n}`; exact-r
bounds, lower bounds, and existence of an attaining distribution for
every feasible moment triple are not formalized), whereas Theorems 2-6
are project-derived results extending this framework to the minimax
selective-oversight game defined by `scaledRisk`, with unknown novelty
in the prior literature (no exhaustive literature search is documented
here). Theorem 1 proves the upper-tail inequalities for all feasible
`w`: for every `1 <= r <= n` and every feasible `w`, the bounds
(i) `binom2(r) * tailMass r w <= S2` when `2 <= r`,
(ii) `r * tailMass r w <= S1`, (iii) for every `u` with `u + 1 < r`,
`((r-u)*(r-u-1)) * tailMass r w <= 2*S2 - 2*u*S1 + u*(u+1)*D`, and
(iv) `(r*n) * tailMass r w <= (n+r-1)*S1 - 2*S2`; and it proves
conditional equality in (iii) for feasible distributions `w` already
supported on `{u, u+1, r}` (low-moment branch) and conditional equality
in (iv) for feasible distributions `w` already supported on `{0, r, n}`
(high-moment branch). It does NOT formalize existence of an attaining
integer or rational distribution for every feasible moment triple.
Exactly-`r` probabilities and lower two-sided bounds from the 1989
paper are not among the compared theorems.

### arXiv:2605.29800v1 - Kohli (28 May 2026)

"Nine Judges, Two Effective Votes: Correlated Errors Undermine LLM
Evaluation Panels", Guneet Kohli. Exact model there: a panel of `k = 9`
LLM judges from 7 families on 1,000 entropy-stratified-sampled items
(ChaosNLI-MNLI primary; ChaosNLI-SNLI and ChaosNLI-AlphaNLI replications;
RewardBench pairwise-preference robustness), gold label = majority of
100 human annotators. For judge `j`, binary error vector
`e_j in {0,1}^1000` (1 iff the judge disagrees with gold);
`phi_{jk}` = pairwise phi coefficient (Pearson correlation of binary
error vectors) over all `C(9,2) = 36` pairs; Kish
`n_eff = k / (1 + (k - 1) * phi_bar)` with `phi_bar` the mean pairwise
phi; eigenvalue alternative `n_eff = k / lambda_max` of the phi
correlation matrix; Condorcet null model: per-judge per-difficulty-bin
(human-entropy terciles) 3x3 confusion matrices
`P(yhat = c' | y = c, j)`, 10,000 independent Monte Carlo simulations per
item, Condorcet gap = predicted-independent minus actual majority-vote
accuracy. Headline empirical results there: `n_eff = 2.18`, 95% CI
`[2.07, 2.31]` on MNLI (`phi_bar = 0.391`; eigenvalue estimate 2.16),
weighted Condorcet gap 22.0pp [19.5, 24.1], permutation `p < 10^-4`,
panel accuracy 72.0% vs best single judge 71.8%; scaling over subsets of
the 9 judges tracks `n_eff(k) = k / (1 + (k - 1) * 0.391)` with asymptote
`1 / phi_bar` approximately 2.6.

Separation: this source is background only. None of these empirical,
simulation-based, Kish/Condorcet, or accuracy claims is formalized,
proved, or claimed here. The six compared statements are the discrete
`Int` statements above; they involve no model judges, no datasets, no
phi correlation, and no `n_eff` quantity.

### arXiv:2611.38906v2 - Gorbett, Shaham, Jana (4 Dec 2026)

"Decomposing and Detecting Shared Error Across Models", Matt Gorbett,
Sina Shaham, Suman Jana. Exact model there: two readers (each a model's
text output or a linear probe on its activations) judge fixed claims;
restricted to false claims, `E_i = 1` iff reader `i` accepts a false
claim, `p_i = P(E_i = 1)`, false agreement
`FA = P(E_1 = 1, E_2 = 1) = p_1 * p_2 + rho * sqrt(p_1 * (1 - p_1)) * sqrt(p_2 * (1 - p_2))`
(Eq. 2, `rho` = Pearson correlation of `E_1, E_2`); Frechet bounds
`max(0, p_1 + p_2 - 1) <= FA <= min(p_1, p_2)` (Eq. 3); complement pairs
with exactly one member true, `A_i` = reader `i` accepts both members,
`F_i` = flip (accepts the false member, rejects the true member),
`FA = P(A_1,A_2) + P(A_1,F_2) + P(F_1,A_2) + P(F_1,F_2)` (Eq. 6);
consistency floor `CF = P(A_1,A_2) <= FA` (Eq. 7); Proposition 1: for
every truth assignment `FA` lies in `[CF, U]` with
`CF = (1/N) * #{a1 = abar1 = a2 = abar2 = 1}` and
`U = (1/N) * #{(a1 and a2) or (abar1 and abar2)}`, both endpoints
attainable (sharp); Corollary 2: the shared-flip rate `P(F_1,F_2)` is not
identified from unlabelled verdicts; risk `RFA = FA / U` with
`CF / U <= RFA <= 1` (Eq. 8). Empirical scope there: 15 open-weight
models (1.7B-405B), five datasets, 498 model-pair-dataset cells,
acceptance threshold `tau = 0.5`.

Separation: this source is background only. Equations (2), (3), (6),
(7), (8), Proposition 1, and Corollary 2 as real/probability statements,
and all empirical/probe/detector results, are not formalized or claimed
here. No probability space, truth-assignment variable, reader, or probe
appears in the Lean statements.

## Verification (all must pass before push)

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror verifiers/verify_judges.cpp -o /tmp/vj && /tmp/vj --audit && rm -f /tmp/vj
python3 verifiers/verify_judges_py.py --audit
lake build CorrelatedJudges.Challenge CorrelatedJudges.Solution CorrelatedJudges
lake env comparator comparator.json
lake env lean --trust=0 CorrelatedJudges/Solution.lean
sha256sum -c SHA256SUMS
```

Both verifiers print `AUDIT PASS drift=0` and exit 0. They are two
independent exact audits (no shared code; `__int128` rational arithmetic
in C++17, `fractions.Fraction` in Python): Boros & Prekopa (1989)
two-moment bounds, conditional equality cases and finite LP sharpness checks for `n in {3, 5, 7}`;
exact `n = 3` saddle duality, the separation iff, and
`7 * V3Det <= 9 * V3Minimax` on a dense feasible grid plus the exact
`9/7` attainment at `(18, 21, 9, 1, 2)`; the general odd-`n` quadratic
bound and strict separation from all `2^(m+1)` deterministic policies
for `n in {3, 5, 7, 9, 11}`, with exact ratio
`(8m^2 + 5m + 1) / (8m^2 + 8m + 2)`; and negative mutation controls.
These audits check finitely many instances and are not Lean theorems.

## Layout

- `CorrelatedJudges/Challenge.lean` - pure-data definitions and the six
  compared theorem targets (`:= by sorry`).
- `CorrelatedJudges/Solution.lean` - identical definitions and statements,
  proved with zero Mathlib and no `sorry`.
- `CorrelatedJudges.lean` - library root re-exporting the solution.
- `comparator.json`, `formalization.yaml` (Palomar v0.4), `SUMMARY.md`,
  `SHA256SUMS`, `verifiers/`.
