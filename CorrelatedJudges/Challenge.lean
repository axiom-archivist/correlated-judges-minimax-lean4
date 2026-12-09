module

@[expose] public section

namespace CorrelatedJudges

def sumRange (f : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

def weightNat (k : Nat) (w : Fin (k + 1) -> Nat) (j : Nat) : Nat :=
  if h : j < k + 1 then w ⟨j, h⟩ else 0

def totalMass (k : Nat) (w : Fin (k + 1) -> Nat) : Nat :=
  sumRange (weightNat k w) (k + 1)

def moment1 (k : Nat) (w : Fin (k + 1) -> Nat) : Nat :=
  sumRange (fun j => j * weightNat k w j) (k + 1)

def moment2 (k : Nat) (w : Fin (k + 1) -> Nat) : Nat :=
  sumRange (fun j => j * (j - 1) * weightNat k w j) (k + 1)

def tailMass (k t : Nat) (w : Fin (k + 1) -> Nat) : Nat :=
  sumRange (fun j => if t ≤ j then weightNat k w j else 0) (k + 1)

def contra1Mass (w : Fin 16 -> Nat) : Nat :=
  sumRange (fun j => if j % 2 = 1 ∧ (j / 2) % 2 = 1 then weightNat 15 w j else 0) 16

def contra2Mass (w : Fin 16 -> Nat) : Nat :=
  sumRange (fun j => if (j / 4) % 2 = 1 ∧ (j / 8) % 2 = 1 then weightNat 15 w j else 0) 16

def judge1FalseMass (w : Fin 16 -> Nat) : Nat :=
  sumRange (fun j => if (j / 2) % 2 = 1 then weightNat 15 w j else 0) 16

def judge2FalseMass (w : Fin 16 -> Nat) : Nat :=
  sumRange (fun j => if (j / 8) % 2 = 1 then weightNat 15 w j else 0) 16

def jointFalseMass (w : Fin 16 -> Nat) : Nat :=
  sumRange (fun j => if (j / 2) % 2 = 1 ∧ (j / 8) % 2 = 1 then weightNat 15 w j else 0) 16

theorem discrete_moment_upper_low_corr (k t m : Nat) (hk : 2 ≤ k) (ht : 2 ≤ t)
    (htk : t ≤ k) (hm : m ≤ t - 2) (w : Fin (k + 1) -> Nat) :
    (t - m) * (t - m - 1) * tailMass k t w + 2 * m * moment1 k w ≤
      moment2 k w + m * (m + 1) * totalMass k w := by
  sorry

theorem discrete_moment_upper_high_corr (k t : Nat) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (htk : t ≤ k) (w : Fin (k + 1) -> Nat) :
    t * k * tailMass k t w + moment2 k w ≤ (t + k - 1) * moment1 k w := by
  sorry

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
          (t + k - 1) * moment1 k w) := by
  sorry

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
      tailMass 3 2 w = 12 ∧ 12 * 17 < 9 * 25 ∧ 2 * 5 < 12) := by
  sorry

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
        jointFalseMass w = qF) := by
  sorry

end CorrelatedJudges
