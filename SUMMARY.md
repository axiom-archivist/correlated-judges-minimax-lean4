# Minimax Selective-Oversight Games for Correlated Binary Judge Panels: Exact Saddle-Point Duality, Sharp 9/7 Price of Determinism, and General Odd-Panel Randomization Separation

Author: Yassir Essai <yassirarchivist@proton.me> | License: MIT
Toolchain: `leanprover/lean4:v4.35.0` | Dependencies: ZERO-Mathlib
(pure `Nat`/`Int`/`Fin`, Lean `module` system, `module` + `@[expose] public section`
in every `.lean` file).

Exactly six compared theorems are claimed, verbatim in
`CorrelatedJudges/Challenge.lean` (148 lines): (1)
`boros_prekopa_two_moment_upper_tail_sharp` — the Boros & Prekopa (1989)
sharp two-moment upper tail bounds and attainment regimes, for all
`1 <= r <= n` and all feasible `w`; (2) `three_judge_minimax_saddle_point`
— exact `n = 3` minimax/maximin duality with value `V3Minimax` for all
feasible `(D, S1, S2, l, L)`; (3)
`three_judge_randomization_separation_iff` — deterministic lower bound
including policy `(1, 0)`, and the exact iff for strict separation;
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
`M1 / D` and `M2 / (2D)` in v1 notation). Theorem 1 formalizes their
sharp two-moment upper tail bounds and attainment regimes; Theorems 2-6
were derived in this project to extend that framework to minimax
randomized selective oversight, and their novelty in the prior
literature is unknown (no exhaustive literature search is documented
here). Kohli (arXiv:2605.29800) and Gorbett et al. (arXiv:2611.38906)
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
| `Challenge.lean` purity | 148 lines; pure-data `def`s plus the 6 compared `:= by sorry` targets; zero `private`, zero helper theorems |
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
