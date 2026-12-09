# Summary — correlated-judges-minimax-lean4

Author: Yassir Essai <yassirarchivist@proton.me> | License: MIT
Toolchain: `leanprover/lean4:v4.35.0` | Dependencies: ZERO-Mathlib
(pure `Nat`/`Fin`, Lean `module` system, `module` + `@[expose] public section`
in every `.lean` file).

Exact discrete moment-LP minimax bounds for correlated multi-agent judges,
formalized over denominator-cleared `Nat` weights. Exactly five compared
theorems are claimed, verbatim in `CorrelatedJudges/Challenge.lean`:
Theorems 1-3 (general discrete moment scope: all stated `Nat` ranges and
all `w : Fin (k + 1) -> Nat`), Theorem 4 (all `r a b : Nat` with
`1 <= r`, `0 < 2 * a < b`, odd panel `2 * r + 1`, plus the concrete
`Fin 4` witness), and Theorem 5 (the six `Fin 4`/`Fin 16` conjuncts,
including `Fin 16` complement-pair masses). See `README.md` and
`formalization.yaml` (Palomar v0.4) for the verbatim types, the exact
arXiv:2605.29800 / arXiv:2611.38906 background claims, and the scope
separation: the arXiv empirical/continuous claims and the classical
Cantelli/Markov-Stieltjes bounds are background only and are not
formalized or claimed as Lean theorems here.

## Verification results (measured locally, all exit code 0)

| Check | Result |
|---|---|
| C++ verifier (`g++ -O3 -std=c++17 -fopenmp -Wall -Wextra -Werror`, `--audit`) | `cases=139400 mismatches=0`, `drift == 0`; odd-k peak PASS; k=3 escalation PASS; mutation controls PASS (detected) |
| Python verifier (`fractions.Fraction`) | `cases=139400 mismatches=0`, `lp_subset=708`, `drift == 0` |
| Cantelli comparison (finite verifier audit only, not a Lean theorem) | `applicable=76080 strict=67841 exceeds=0` |
| `lake build CorrelatedJudges.Challenge CorrelatedJudges.Solution CorrelatedJudges` | Build completed successfully |
| Real comparator (`lake env comparator comparator.json`, landrun + lean4export from `install-comparator`) | `Your solution is okay!` |
| `lake env lean --trust=0 CorrelatedJudges/Solution.lean` | exit 0 |
| `grep` purity scan of `Solution.lean` | zero `sorry`, zero `native_decide`, zero custom `axiom` |
| `Challenge.lean` purity | 114 lines; only pure-data `def`s and the 5 compared `:= by sorry` targets; zero `private`, zero helper theorems |
| `sha256sum -c SHA256SUMS` | passes (100%) |
| Tracked artifacts | `lake-manifest.json` committed (zero packages); no `.lake/`, `.olean`, `.ilean`, `.o`, `.c` tracked |

Build note: `lake build` emits only linter warnings (unused simp
arguments / binder names kept identical to `Challenge.lean` for the
comparator statement equality); there are no errors.

## Deliverables

- `CorrelatedJudges/Challenge.lean`, `CorrelatedJudges/Solution.lean`,
  `CorrelatedJudges.lean`
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`
- `comparator.json` (only the 5 flagship theorems;
  `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`)
- `formalization.yaml` (v0.4), `README.md`, `SUMMARY.md`, `SHA256SUMS`
- `verifiers/verify_judges.cpp`, `verifiers/verify_judges_py.py`
- `.github/workflows/palomar-preflight.yml` (comparator invoked via
  `lake env "$RUNNER_TEMP/comparator/.lake/build/bin/comparator" comparator.json`)

Commit SHA: see `git log -1 --format=%H` (reported with the push).
