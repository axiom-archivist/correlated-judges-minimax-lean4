module

@[expose] public section

namespace CorrelatedJudges

def binom2 (k : Nat) : Int := Int.ofNat (k * (k - 1) / 2)

def finSum : (k : Nat) → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, f => finSum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩

def totalMass {n : Nat} (w : Fin (n + 1) → Int) : Int := finSum (n + 1) w

def momentS1 {n : Nat} (w : Fin (n + 1) → Int) : Int :=
  finSum (n + 1) (fun k => (k.val : Int) * w k)

def momentS2 {n : Nat} (w : Fin (n + 1) → Int) : Int :=
  finSum (n + 1) (fun k => binom2 k.val * w k)

def IsFeasibleDist {n : Nat} (D S1 S2 : Int) (w : Fin (n + 1) → Int) : Prop :=
  (∀ k, 0 ≤ w k) ∧ totalMass w = D ∧ momentS1 w = S1 ∧ momentS2 w = S2

def tailMass {n : Nat} (r : Nat) (w : Fin (n + 1) → Int) : Int :=
  finSum (n + 1) (fun k => if r ≤ k.val then w k else 0)

def IsValidPolicy {m : Nat} (Q : Int) (a : Fin (m + 1) → Int) : Prop :=
  0 < Q ∧ ∀ j, 0 ≤ a j ∧ a j ≤ Q

def IsDetPolicy {m : Nat} (Q : Int) (a : Fin (m + 1) → Int) : Prop :=
  0 < Q ∧ ∀ j, a j = 0 ∨ a j = Q

def scaledRisk {m : Nat} (Q : Int) (a : Fin (m + 1) → Int) (l L : Int)
    (w : Fin (2 * m + 2) → Int) : Int :=
  finSum (m + 1) (fun j => let pk := w ⟨m + 1 + j.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (m + 1))
        (Nat.le_of_eq ((Nat.two_mul (m + 1)).symm.trans (Nat.mul_succ 2 m)))⟩;
    let pnk := w ⟨m - j.val,
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le m j.val)
        (Nat.le_mul_of_pos_left m (Nat.succ_pos 1)))
        (Nat.lt_add_of_pos_right (Nat.succ_pos 1))⟩;
    L * a j * pk + l * (Q - a j) * (pk + pnk))

def Feasible3 (D S1 S2 : Int) : Prop :=
  0 < D ∧ 0 ≤ S2 ∧ S2 ≤ S1 ∧ S1 - S2 ≤ D ∧ 2 * S1 - S2 ≤ 3 * D

def val3Esc (D l : Int) : Int := 3 * l * D

def val3Unam (D S1 S2 l L : Int) : Int :=
  L * min S2 (3 * (D - S1 + S2)) + 3 * l * (S1 - S2)

def val3Maj (S1 S2 L : Int) : Int := L * (3 * S2 - 2 * max 0 (2 * S2 - S1))

def val3Rand (S1 S2 l L : Int) : Int := L * S2 + 2 * l * (S1 - S2)

def V3Det (D S1 S2 l L : Int) : Int :=
  min (val3Esc D l) (min (val3Unam D S1 S2 l L) (val3Maj S1 S2 L))

def V3Minimax (D S1 S2 l L : Int) : Int := min (V3Det D S1 S2 l L) (val3Rand S1 S2 l L)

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
          (((n : Int) + (r : Int) - 1) * S1 - 2 * S2)) := by
  sorry

theorem three_judge_minimax_saddle_point :
    ∀ (D S1 S2 l L : Int), Feasible3 D S1 S2 → 0 < L → 0 ≤ l → l ≤ L →
      (∃ (Q : Int) (a : Fin 2 → Int), IsValidPolicy Q a ∧
        ∀ (K : Int), 0 < K → ∀ w : Fin 4 → Int,
          IsFeasibleDist (K * D) (K * S1) (K * S2) w →
            3 * scaledRisk Q a l L w ≤ Q * (K * V3Minimax D S1 S2 l L)) ∧
      (∃ w : Fin 4 → Int, IsFeasibleDist (3 * L * D) (3 * L * S1) (3 * L * S2) w ∧
        ∀ (Q : Int) (a : Fin 2 → Int), IsValidPolicy Q a →
          Q * (3 * L * V3Minimax D S1 S2 l L) ≤ 3 * scaledRisk Q a l L w) := by
  sorry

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
          min (L * min S2 (3 * (D - S1 + S2))) (3 * l * (D - S1 + S2))) := by
  sorry

theorem three_judge_price_of_determinism_exact :
    (∀ (D S1 S2 l L : Int), Feasible3 D S1 S2 → 0 < L → 0 ≤ l → l ≤ L →
      7 * V3Det D S1 S2 l L ≤ 9 * V3Minimax D S1 S2 l L) ∧
    (∃ (D S1 S2 l L : Int), Feasible3 D S1 S2 ∧ 0 < L ∧ 0 ≤ l ∧ l ≤ L ∧
      0 < V3Minimax D S1 S2 l L ∧
      7 * V3Det D S1 S2 l L = 9 * V3Minimax D S1 S2 l L) := by
  sorry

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
            (((2 * m : Nat) : Int) * momentS1 w - 2 * momentS2 w) := by
  sorry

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
        2 * (((2 * m + 1) * (2 * m + 1) : Nat) : Int)) := by
  sorry

end CorrelatedJudges
