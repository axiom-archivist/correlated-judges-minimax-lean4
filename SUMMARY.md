# Minimax Selective-Oversight Games for Correlated Binary Judge Panels: Exact Saddle-Point Duality, Sharp 9/7 Price of Determinism, and General Odd-Panel Randomization Separation

Author: Yassir Essai <yassirarchivist@proton.me> | License: MIT
Toolchain: `leanprover/lean4:v4.35.0` | Dependencies: ZERO-Mathlib
(pure `Nat`/`Int`/`Fin`, Lean `module` system, `module` + `@[expose] public section`
in every `.lean` file).

Exactly six compared theorems are claimed, verbatim in
`CorrelatedJudges/Challenge.lean` (153 lines): (1)
`boros_prekopa_two_moment_upper_tail_sharp` — Theorem 1 partially
formalizes Boros & Prekopa (1989) (specifically the discrete two-moment
upper-tail inequalities for P(at least r) for all `1 <= r <= n` and all
feasible `w`, and conditional equality characterizations for feasible
distributions already supported on `{u, u+1, r}` or `{0, r, n}`; exact-r
bounds, lower bounds, and existence of an attaining distribution for
every feasible moment triple are not formalized; it does NOT formalize
existence of an attaining integer or rational distribution for every
feasible moment triple); (2) `three_judge_minimax_saddle_point`
— exact `n = 3` minimax/maximin duality over the rational
probability-distribution game `P in Delta_Q({0, 1, 2, 3})` matching
`(S1/D, S2/D)` (equivalently `IsFeasibleDist (K*D) (K*S1) (K*S2) w` for
arbitrary `K > 0`, `P_k = w(k) / (K * D)`), with normalized saddle value
`V3Minimax / (3 * L * D)`, for all feasible `(D, S1, S2, l, L)`;
dividing its upper bound (which quantifies over all `K > 0`) by
`3 * Q * L * K * D` caps normalized risk at
`<= V3Minimax / (3 * L * D)` for every rational distribution matching
`(S1/D, S2/D)`; its lower-bound witness `w*` normalized by
`3 * L * D` (`K = 3 * L`, mass `3 * L * D`) forces normalized risk
`>= V3Minimax / (3 * L * D)` against every valid policy; Theorem
3's deterministic upper bound quantifies over all `K > 0`, so dividing
by `3 * Q * L * K * D` shows the chosen deterministic policy caps
normalized risk at `<= V3Det / (3 * L * D)` for every rational
probability distribution matching `(S1/D, S2/D)`; and Theorem 3's
deterministic lower-bound witnesses normalized by `3 * D` (`K = 3`,
mass `3 * D`) force normalized risk `>= V3Det / (3 * L * D)` against
each deterministic policy; NO saddle-point, strict-separation, or
`9/7` claim is made for a fixed-mass integer-weight game of fixed sum
`D` (e.g. `(2, 2, 1, 1, 3)`); (3)
`three_judge_randomization_separation_iff` — there exists a
deterministic policy with `3 * scaledRisk Q a l L w <=
Q * (K * V3Det D S1 S2 l L)` for every `K > 0` and every feasible `w`,
every deterministic policy has a feasible witness with
`Q * (3 * V3Det ...) <= 3 * scaledRisk Q a l L w`, and the exact iff
for strict separation, so `V3Det / (3 * L * D)` is both an upper and a
lower bound on the deterministic minimax value over
`Delta_Q({0, 1, 2, 3})`;
(4) `three_judge_price_of_determinism_exact` — universal
`7 * V3Det <= 9 * V3Minimax` with exact attainment
`7 * 54 = 9 * 42` at `(18, 21, 9, 1, 2)`; (5)
`odd_panel_quadratic_randomized_oversight_bound` — the quadratic
randomized policy bound for every odd panel `n = 2*m + 1`, `m >= 1`;
(6) `odd_panel_universal_randomization_separation` — separation from
every deterministic policy and the randomized upper bound with exact
ratio `(8m^2 + 5m + 1) / (8m^2 + 8m + 2)`.

Citation: Endre Boros and Andras Prekopa (1989), "Closed Form Two-Sided
Bounds for Probabilities That at Least r and Exactly r out of n Events
Occur", Mathematics of Operations Research 14(2): 317-342, DOI:
10.1287/moor.14.2.317. Notation mapping: for total mass `D > 0`,
`S1(w) = sum_k k * w(k)` and `S2(w) = sum_k binom2(k) * w(k)`; the 1989
first two binomial moments are `S1 / D` and `S2 / D` (equivalently
`M1 / D` and `M2 / (2D)` in v1 notation). For total mass `D > 0`,
`P_k = w(k) / D` (normalized moments `S1 / D`, `S2 / D`);
`scaledRisk Q a l L w / (Q * L)` is the total unnormalized weighted loss
in units of `L` (`sum_j [(a_j/Q) * w(m+1+j) + (l/L) * (1 - a_j/Q) *
(w(m+1+j) + w(m-j))]`, which equals `D` times expected risk), whereas
`scaledRisk Q a l L w / (Q * L * D)` is the normalized expected risk in
probabilities `P_k = w(k) / D`
(`sum_j [(a_j/Q) * P_{m+1+j} + (l/L) * (1 - a_j/Q) * (P_{m+1+j} + P_{m-j})]`,
with `lambda = l / L`); for `n = 3` the normalized
saddle value is `V3Minimax / (3 * L * D)` and the normalized
deterministic minimax value is `V3Det / (3 * L * D)`. Theorem 1
partially formalizes Boros & Prekopa (1989): it proves the upper-tail
inequalities for all feasible `w` and conditional equality only for
feasible `w` already supported on `{u, u+1, r}` or `{0, r, n}`; it does
NOT formalize existence of an attaining integer or rational
distribution for every feasible moment triple. Theorems 2-6 are
project-derived results extending that framework to the minimax
selective-oversight game defined by `scaledRisk`, with unknown novelty
in the prior literature (no exhaustive literature search is documented
here); the `V3Minimax < V3Det` criterion and
`7 * V3Det <= 9 * V3Minimax` describe the rational
probability-distribution game above, not a fixed-mass integer-weight
game of sum `D`. Kohli (arXiv:2605.29800) and Gorbett et al. (arXiv:2611.38906)
are background only; their exact claims and the scope separation are in
`README.md` and `formalization.yaml`.

## Verification results (measured locally, all exit code 0)

| Check | Result |
|---|---|
| C++ verifier (`g++ -O3 -std=c++17 -Wall -Wextra -Werror`, `--audit`) | `cases=364055 mutations=4 failures=0`, `AUDIT PASS drift=0` |
| Python verifier (`python3 verifiers/verify_judges_py.py --audit`, `fractions.Fraction`) | `cases=357736 mutations=4 failures=0`, `AUDIT PASS drift=0` |
| `lake build CorrelatedJudges.Challenge CorrelatedJudges.Solution CorrelatedJudges` | Build completed successfully |
| Real comparator (`lake env comparator comparator.json`) | `Your solution is okay!` |
| `lake env lean --trust=0 CorrelatedJudges/Solution.lean` | exit 0 |
| `lake env leanchecker --paranoid CorrelatedJudges.Solution` | exit 0 |
| `#print axioms` for all six theorems | each depends only on `[propext, Classical.choice, Quot.sound]` |
| `grep` purity scan of `Solution.lean` | zero `sorry`, zero `native_decide`, zero custom `axiom` |
| `Challenge.lean` purity | 153 lines; pure-data `def`s plus the 6 compared `:= by sorry` targets; zero `private`, zero helper theorems |
| `python3 -c 'import yaml; yaml.safe_load(...)'` | `YAML OK` |
| `sha256sum -c SHA256SUMS` | passes (100%) |
| Tracked artifacts | `lake-manifest.json` committed (zero packages); no `.lake/`, `.olean`, `.ilean`, `.o`, `.c` tracked |

Build note: `lake build` emits only linter warnings (unused simp
arguments / binder names kept matching `Challenge.lean` for comparator
statement equality); there are no errors.

## Deliverables

- `CorrelatedJudges/Challenge.lean`, `CorrelatedJudges/Solution.lean`,
  `CorrelatedJudges.lean`
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`
- `comparator.json` (only the 6 theorems above;
  `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`)
- `formalization.yaml` (v0.4), `README.md`, `SUMMARY.md`, `SHA256SUMS`
- `verifiers/verify_judges.cpp`, `verifiers/verify_judges_py.py`
- `.github/workflows/palomar-preflight.yml` (comparator invoked via
  `lake env "$RUNNER_TEMP/comparator/.lake/build/bin/comparator" comparator.json`)

Commit SHA: see `git log -1 --format=%H` (reported with the push).
