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

def support2Weight {k : Nat} (a b x y : Nat) : Fin (k + 1) -> Nat :=
  fun j => if j.val = a then x else if j.val = b then y else 0

def support3Weight {k : Nat} (a b c x y z : Nat) : Fin (k + 1) -> Nat :=
  fun j => if j.val = a then x else if j.val = b then y else if j.val = c then z else 0

def support4Weight {k : Nat} (a b c d v1 v2 v3 v4 : Nat) : Fin (k + 1) -> Nat :=
  fun j => if j.val = a then v1 else if j.val = b then v2 else
    if j.val = c then v3 else if j.val = d then v4 else 0

theorem sumRange_congr {f g : Nat -> Nat} {n : Nat} (h : ∀ j, j < n → f j = g j) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem sumRange_mono {f g : Nat -> Nat} {n : Nat} (h : ∀ j, j < n → f j ≤ g j) :
    sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun j hj => h j (Nat.lt_succ_of_lt hj)))
      (h n (Nat.lt_succ_self n))

theorem sumRange_add {f g : Nat -> Nat} {n : Nat} :
    sumRange (fun j => f j + g j) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange]; rw [ih]; omega

theorem sumRange_const_mul {f : Nat -> Nat} {c n : Nat} :
    sumRange (fun j => c * f j) n = c * sumRange f n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange]; rw [ih]; rw [Nat.mul_add]

theorem sumRange_single {a x n : Nat} :
    sumRange (fun j => if j = a then x else 0) n = if a < n then x else 0 := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange]
    rw [ih]
    by_cases ha : a < n
    · have h1 : a < n + 1 := Nat.lt_succ_of_lt ha
      have h2 : ¬(n = a) := by omega
      simp [ha, h1, h2]
    · by_cases hna : n = a
      · subst hna; simp [ha]
      · have h1 : ¬(a < n + 1) := by omega
        simp [ha, h1, hna]

theorem sumRange_single_mul {a x n : Nat} (g : Nat -> Nat) :
    sumRange (fun j => g j * (if j = a then x else 0)) n =
      if a < n then g a * x else 0 := by
  have h : ∀ j, j < n → g j * (if j = a then x else 0) =
      (if j = a then g a * x else 0) := by
    intro j _
    by_cases hj : j = a
    · subst hj; simp
    · simp [hj]
  rw [sumRange_congr h, sumRange_single]

theorem sumRange_support2 {N a b x y : Nat} (hab : a ≠ b) (ha : a < N) (hb : b < N)
    (g : Nat -> Nat) :
    sumRange (fun j => g j * (if j = a then x else if j = b then y else 0)) N =
      g a * x + g b * y := by
  have hpoint : ∀ j, j < N →
      g j * (if j = a then x else if j = b then y else 0) =
        (g j * (if j = a then x else 0)) + (g j * (if j = b then y else 0)) := by
    intro j _
    by_cases h1 : j = a
    · subst h1; simp [hab]
    · by_cases h2 : j = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [sumRange_congr hpoint, sumRange_add, sumRange_single_mul, sumRange_single_mul]
  simp [ha, hb]

theorem sumRange_support3 {N a b c x y z : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a < N) (hb : b < N) (hc : c < N) (g : Nat -> Nat) :
    sumRange (fun j => g j * (if j = a then x else if j = b then y else if j = c then z else 0)) N =
      g a * x + g b * y + g c * z := by
  have hpoint : ∀ j, j < N →
      g j * (if j = a then x else if j = b then y else if j = c then z else 0) =
        (g j * (if j = a then x else 0)) + (g j * (if j = b then y else 0)) +
          (g j * (if j = c then z else 0)) := by
    intro j _
    by_cases h1 : j = a
    · subst h1; simp [hab, hac]
    · by_cases h2 : j = b
      · subst h2; simp [h1, hbc]
      · by_cases h3 : j = c
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]
  rw [sumRange_congr hpoint, sumRange_add, sumRange_add,
    sumRange_single_mul, sumRange_single_mul, sumRange_single_mul]
  simp [ha, hb, hc]

theorem sumRange_support4 {N a b c d x y z u : Nat} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N) (g : Nat -> Nat) :
    sumRange (fun j => g j * (if j = a then x else if j = b then y else
      if j = c then z else if j = d then u else 0)) N =
      g a * x + g b * y + g c * z + g d * u := by
  have hpoint : ∀ j, j < N →
      g j * (if j = a then x else if j = b then y else if j = c then z else
        if j = d then u else 0) =
        ((g j * (if j = a then x else 0)) + (g j * (if j = b then y else 0))) +
          ((g j * (if j = c then z else 0)) + (g j * (if j = d then u else 0))) := by
    intro j _
    by_cases h1 : j = a
    · subst h1; simp [hab, hac, had]
    · by_cases h2 : j = b
      · subst h2; simp [h1, hbc, hbd]
      · by_cases h3 : j = c
        · subst h3; simp [h1, h2, hcd]
        · by_cases h4 : j = d
          · subst h4; simp [h1, h2, h3]
          · simp [h1, h2, h3, h4]
  rw [sumRange_congr hpoint, sumRange_add, sumRange_add, sumRange_add,
    sumRange_single_mul, sumRange_single_mul, sumRange_single_mul, sumRange_single_mul]
  simp [ha, hb, hc, hd]
  omega

theorem ident_low_le {j m : Nat} (h : j ≤ m) :
    j * (j - 1) + m * (m + 1) = 2 * m * j + (m - j) * (m - j + 1) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  subst hd
  simp only [Nat.add_sub_cancel_left]
  cases j with
  | zero => simp
  | succ j => grind

theorem ident_low_ge {j m : Nat} (h : m + 1 ≤ j) :
    j * (j - 1) + m * (m + 1) = 2 * m * j + (j - m) * (j - m - 1) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  have hj : j = m + (d + 1) := by omega
  subst hj
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  grind

theorem ident_low_tail (m s u : Nat) :
    (m + s + u) * (m + s + u - 1) + m * (m + 1) =
      s * (s - 1) + 2 * m * (m + s + u) + u * (2 * s + u - 1) := by
  cases s with
  | zero => cases u with
    | zero => cases m with
      | zero => simp
      | succ m => simp; grind
    | succ u => simp; grind
  | succ s => cases u with
    | zero => simp; grind
    | succ u => simp; grind

theorem ident_high_tail (t u v : Nat) :
    t * (t + (u + v)) + (t + u) * (t + u - 1) + u * v =
      (t + (t + (u + v)) - 1) * (t + u) := by
  cases t with
  | zero => cases u with
    | zero => simp
    | succ u => simp; grind
  | succ t => simp; grind

theorem ident_high_low {j t k : Nat} (hj : j ≤ t) :
    j * (j - 1) ≤ (t + k - 1) * j := by
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.succ_sub_one]
    have h1 : j ≤ t + k - 1 := by omega
    calc (j + 1) * j ≤ (j + 1) * (t + k - 1) := Nat.mul_le_mul_left _ h1
      _ = (t + k - 1) * (j + 1) := Nat.mul_comm _ _

theorem discrete_moment_upper_low_corr (k t m : Nat) (hk : 2 ≤ k) (ht : 2 ≤ t)
    (htk : t ≤ k) (hm : m ≤ t - 2) (w : Fin (k + 1) -> Nat) :
    (t - m) * (t - m - 1) * tailMass k t w + 2 * m * moment1 k w ≤
      moment2 k w + m * (m + 1) * totalMass k w := by
  have key : ∀ j : Nat,
      (t - m) * (t - m - 1) * (if t ≤ j then weightNat k w j else 0) +
        2 * m * (j * weightNat k w j) ≤
        j * (j - 1) * weightNat k w j + m * (m + 1) * weightNat k w j := by
    intro j
    by_cases hjt : t ≤ j
    · obtain ⟨s, hs⟩ : ∃ s, t = m + s := ⟨t - m, by omega⟩
      obtain ⟨u, hu⟩ : ∃ u, j = m + s + u := ⟨j - (m + s), by omega⟩
      subst hs
      subst hu
      have hident := ident_low_tail m s u
      have hle : s * (s - 1) + 2 * m * (m + s + u) ≤
          (m + s + u) * (m + s + u - 1) + m * (m + 1) := by omega
      have hmul := Nat.mul_le_mul_right (weightNat k w (m + s + u)) hle
      simp only [Nat.add_sub_cancel_left, ite_eq_left (Nat.le_add_right (m + s) u)]
      calc s * (s - 1) * weightNat k w (m + s + u) +
            2 * m * ((m + s + u) * weightNat k w (m + s + u))
          = (s * (s - 1) + 2 * m * (m + s + u)) * weightNat k w (m + s + u) := by grind
        _ ≤ ((m + s + u) * (m + s + u - 1) + m * (m + 1)) *
            weightNat k w (m + s + u) := hmul
        _ = (m + s + u) * (m + s + u - 1) * weightNat k w (m + s + u) +
            m * (m + 1) * weightNat k w (m + s + u) := by grind
    · simp only [ite_eq_right hjt, Nat.mul_zero, Nat.zero_add]
      by_cases hjm : j ≤ m
      · have hident := ident_low_le hjm
        have hle : 2 * m * j ≤ j * (j - 1) + m * (m + 1) := by omega
        have hmul := Nat.mul_le_mul_right (weightNat k w j) hle
        calc 2 * m * (j * weightNat k w j)
            = (2 * m * j) * weightNat k w j := by grind
          _ ≤ (j * (j - 1) + m * (m + 1)) * weightNat k w j := hmul
          _ = j * (j - 1) * weightNat k w j + m * (m + 1) * weightNat k w j := by grind
      · have hident := ident_low_ge (show m + 1 ≤ j by omega)
        have hle : 2 * m * j ≤ j * (j - 1) + m * (m + 1) := by omega
        have hmul := Nat.mul_le_mul_right (weightNat k w j) hle
        calc 2 * m * (j * weightNat k w j)
            = (2 * m * j) * weightNat k w j := by grind
          _ ≤ (j * (j - 1) + m * (m + 1)) * weightNat k w j := hmul
          _ = j * (j - 1) * weightNat k w j + m * (m + 1) * weightNat k w j := by grind
  have eL : (t - m) * (t - m - 1) * tailMass k t w + 2 * m * moment1 k w =
      sumRange (fun j => (t - m) * (t - m - 1) *
        (if t ≤ j then weightNat k w j else 0) +
        2 * m * (j * weightNat k w j)) (k + 1) := by
    unfold tailMass moment1
    rw [← sumRange_const_mul, ← sumRange_const_mul, ← sumRange_add]
  have eR : moment2 k w + m * (m + 1) * totalMass k w =
      sumRange (fun j => j * (j - 1) * weightNat k w j +
        m * (m + 1) * weightNat k w j) (k + 1) := by
    unfold moment2 totalMass
    rw [← sumRange_const_mul, ← sumRange_add]
  rw [eL, eR]
  exact sumRange_mono (fun j _ => key j)

theorem discrete_moment_upper_high_corr (k t : Nat) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (htk : t ≤ k) (w : Fin (k + 1) -> Nat) :
    t * k * tailMass k t w + moment2 k w ≤ (t + k - 1) * moment1 k w := by
  have key : ∀ j : Nat, j ≤ k →
      t * k * (if t ≤ j then weightNat k w j else 0) +
        j * (j - 1) * weightNat k w j ≤
        (t + k - 1) * (j * weightNat k w j) := by
    intro j hjk
    by_cases hjt : t ≤ j
    · obtain ⟨u, hu⟩ : ∃ u, j = t + u := ⟨j - t, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, k = t + (u + v) := ⟨k - t - u, by omega⟩
      subst hu
      subst hv
      have hident := ident_high_tail t u v
      have hle : t * (t + (u + v)) + (t + u) * (t + u - 1) ≤
          (t + (t + (u + v)) - 1) * (t + u) := by omega
      have hmul := Nat.mul_le_mul_right (weightNat (t + (u + v)) w (t + u)) hle
      simp only [ite_eq_left (Nat.le_add_right t u)]
      calc t * (t + (u + v)) * weightNat (t + (u + v)) w (t + u) +
            (t + u) * (t + u - 1) * weightNat (t + (u + v)) w (t + u)
          = (t * (t + (u + v)) + (t + u) * (t + u - 1)) *
            weightNat (t + (u + v)) w (t + u) := by grind
        _ ≤ ((t + (t + (u + v)) - 1) * (t + u)) *
            weightNat (t + (u + v)) w (t + u) := hmul
        _ = (t + (t + (u + v)) - 1) * ((t + u) * weightNat (t + (u + v)) w (t + u)) := by
            grind
    · simp only [ite_eq_right hjt, Nat.mul_zero, Nat.zero_add]
      have hle : j * (j - 1) ≤ (t + k - 1) * j :=
        ident_high_low (show j ≤ t by omega)
      have hmul := Nat.mul_le_mul_right (weightNat k w j) hle
      calc j * (j - 1) * weightNat k w j
          = (j * (j - 1)) * weightNat k w j := by grind
        _ ≤ ((t + k - 1) * j) * weightNat k w j := hmul
        _ = (t + k - 1) * (j * weightNat k w j) := by grind
  have eL : t * k * tailMass k t w + moment2 k w =
      sumRange (fun j => t * k * (if t ≤ j then weightNat k w j else 0) +
        j * (j - 1) * weightNat k w j) (k + 1) := by
    unfold tailMass moment2
    rw [← sumRange_const_mul, ← sumRange_add]
  have eR : (t + k - 1) * moment1 k w =
      sumRange (fun j => (t + k - 1) * (j * weightNat k w j)) (k + 1) := by
    unfold moment1
    rw [← sumRange_const_mul]
  rw [eL, eR]
  exact sumRange_mono (fun j hj => key j (by omega))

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
  constructor
  · intro k t m D M1 M2 hk ht htk hm h1 h2 h3
    obtain ⟨s0, hs0⟩ : ∃ s0, t = m + (s0 + 2) := ⟨t - m - 2, by omega⟩
    subst hs0
    obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨b0, hb0⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨a0, ha0⟩ := Nat.exists_eq_add_of_le h3
    rw [show (m + (s0 + 2)) + m - 1 = 2 * m + s0 + 1 from by omega] at hb0
    rw [show (m + (s0 + 2)) + m = 2 * m + s0 + 2 from by omega] at ha0
    have hw : ∀ j, j < k + 1 → weightNat k (support3Weight m (m + 1) (m + (s0 + 2)) ((s0 + 1) * a0) ((s0 + 2) * b0) g) j =
        (if j = m then (s0 + 1) * a0
         else if j = m + 1 then (s0 + 2) * b0
         else if j = m + (s0 + 2) then g else 0) := by
      intro j hj
      simp [weightNat, support3Weight, hj]
    have hab : m ≠ m + 1 := by omega
    have hac : m ≠ m + (s0 + 2) := by omega
    have hbc : m + 1 ≠ m + (s0 + 2) := by omega
    have hmk : m < k + 1 := by omega
    have hm1k : m + 1 < k + 1 := by omega
    have htk2 : m + (s0 + 2) < k + 1 := by omega
    have hs1 : s0 + 2 - 1 = s0 + 1 := by omega
    have htot : totalMass k (support3Weight m (m + 1) (m + (s0 + 2)) ((s0 + 1) * a0) ((s0 + 2) * b0) g) = (s0 + 2) * (s0 + 1) * D := by
      have hid : (s0 + 1) * a0 + (s0 + 2) * b0 + g = (s0 + 2) * (s0 + 1) * D := by
        grind
      unfold totalMass
      rw [sumRange_congr hw]
      have h := sumRange_support3 (x := (s0 + 1) * a0) (y := (s0 + 2) * b0) (z := g)
        (g := fun _ => 1) hab hac hbc hmk hm1k htk2
      simp only [Nat.one_mul] at h
      rw [h, hid]
    have hmom1 : moment1 k (support3Weight m (m + 1) (m + (s0 + 2)) ((s0 + 1) * a0) ((s0 + 2) * b0) g) = (s0 + 2) * (s0 + 1) * M1 := by
      have hid : m * ((s0 + 1) * a0) + (m + 1) * ((s0 + 2) * b0) + (m + (s0 + 2)) * g =
          (s0 + 2) * (s0 + 1) * M1 := by grind
      unfold moment1
      rw [sumRange_congr (fun j hj => by rw [hw j hj])]
      rw [sumRange_support3 (g := fun j => j) hab hac hbc hmk hm1k htk2, hid]
    have hmom2 : moment2 k (support3Weight m (m + 1) (m + (s0 + 2)) ((s0 + 1) * a0) ((s0 + 2) * b0) g) = (s0 + 2) * (s0 + 1) * M2 := by
      have hid : m * (m - 1) * ((s0 + 1) * a0) + (m + 1) * m * ((s0 + 2) * b0) +
          (m + (s0 + 2)) * (m + (s0 + 2) - 1) * g = (s0 + 2) * (s0 + 1) * M2 := by
        cases m with
        | zero => simp at hg hb0 ha0 ⊢; grind
        | succ m => grind
      unfold moment2
      rw [sumRange_congr (fun j hj => by rw [hw j hj])]
      rw [sumRange_support3 (g := fun j => j * (j - 1)) hab hac hbc hmk hm1k htk2]
      simp only [Nat.add_sub_cancel]
      exact hid
    have htail : tailMass k (m + (s0 + 2)) (support3Weight m (m + 1) (m + (s0 + 2)) ((s0 + 1) * a0) ((s0 + 2) * b0) g) = g := by
      have hcong : ∀ j, j < k + 1 →
          (if m + (s0 + 2) ≤ j then weightNat k (support3Weight m (m + 1) (m + (s0 + 2)) ((s0 + 1) * a0) ((s0 + 2) * b0) g) j else 0) =
            (if m + (s0 + 2) ≤ j then (1 : Nat) else 0) *
              (if j = m then (s0 + 1) * a0
               else if j = m + 1 then (s0 + 2) * b0
               else if j = m + (s0 + 2) then g else 0) := by
        intro j hj
        rw [hw j hj]
        by_cases hle : m + (s0 + 2) ≤ j <;> simp [hle]
      unfold tailMass
      rw [sumRange_congr hcong]
      rw [sumRange_support3 (g := fun j => if m + (s0 + 2) ≤ j then 1 else 0)
        hab hac hbc hmk hm1k htk2]
      have e1 : ¬(m + (s0 + 2) ≤ m) := by omega
      have e2 : ¬(m + (s0 + 2) ≤ m + 1) := by omega
      simp [e1, e2]
    refine ⟨support3Weight m (m + 1) (m + (s0 + 2)) ((s0 + 1) * a0) ((s0 + 2) * b0) g, ?_, ?_, ?_, ?_⟩
    · simp only [Nat.add_sub_cancel_left, hs1]
      exact htot
    · simp only [Nat.add_sub_cancel_left, hs1]
      exact hmom1
    · simp only [Nat.add_sub_cancel_left, hs1]
      exact hmom2
    · simp only [Nat.add_sub_cancel_left, hs1]
      rw [htail, hmom1, hmom2, htot]
      grind
  · intro k t D M1 M2 hk ht htk hA1 hB1 hC1
    obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    subst hs
    obtain ⟨u, hu⟩ : ∃ u, k = s + u + 2 := ⟨k - s - 2, by omega⟩
    subst hu
    obtain ⟨sA, hsA⟩ := Nat.exists_eq_add_of_le hA1
    obtain ⟨sB, hsB⟩ := Nat.exists_eq_add_of_le hB1
    obtain ⟨sC, hsC⟩ := Nat.exists_eq_add_of_le hC1
    rw [show (s + 1) - 1 = s from by omega] at hsA
    rw [show (s + u + 2) - 1 = s + u + 1 from by omega] at hsB
    rw [show (s + 1) + (s + u + 2) - 1 = 2 * s + u + 2 from by omega] at hsC
    have hw : ∀ j, j < s + u + 2 + 1 → weightNat (s + u + 2) (support3Weight 0 (s + 1) (s + u + 2) ((u + 1) * sC) ((s + u + 2) * sB) ((s + 1) * sA)) j =
        (if j = 0 then (u + 1) * sC
         else if j = s + 1 then (s + u + 2) * sB
         else if j = s + u + 2 then (s + 1) * sA else 0) := by
      intro j hj
      simp [weightNat, support3Weight, hj]
    have hab : (0 : Nat) ≠ s + 1 := by omega
    have hac : (0 : Nat) ≠ s + u + 2 := by omega
    have hbc : s + 1 ≠ s + u + 2 := by omega
    have ha0 : (0 : Nat) < s + u + 2 + 1 := by omega
    have hb1 : s + 1 < s + u + 2 + 1 := by omega
    have hc2 : s + u + 2 < s + u + 2 + 1 := by omega
    have hsub : s + u + 2 - (s + 1) = u + 1 := by omega
    have htot : totalMass (s + u + 2) (support3Weight 0 (s + 1) (s + u + 2) ((u + 1) * sC) ((s + u + 2) * sB) ((s + 1) * sA)) = (s + 1) * (s + u + 2) * (u + 1) * D := by
      have hid : (u + 1) * sC + (s + u + 2) * sB + (s + 1) * sA =
          (s + 1) * (s + u + 2) * (u + 1) * D := by grind
      unfold totalMass
      rw [sumRange_congr hw]
      have h := sumRange_support3 (x := (u + 1) * sC) (y := (s + u + 2) * sB)
        (z := (s + 1) * sA) (g := fun _ => 1) hab hac hbc ha0 hb1 hc2
      simp only [Nat.one_mul] at h
      rw [h, hid]
    have hmom1 : moment1 (s + u + 2) (support3Weight 0 (s + 1) (s + u + 2) ((u + 1) * sC) ((s + u + 2) * sB) ((s + 1) * sA)) = (s + 1) * (s + u + 2) * (u + 1) * M1 := by
      have hid : (s + 1) * ((s + u + 2) * sB) + (s + u + 2) * ((s + 1) * sA) =
          (s + 1) * (s + u + 2) * (u + 1) * M1 := by grind
      unfold moment1
      rw [sumRange_congr (fun j hj => by rw [hw j hj])]
      rw [sumRange_support3 (g := fun j => j) hab hac hbc ha0 hb1 hc2]
      simp only [Nat.zero_mul, Nat.zero_add]
      exact hid
    have hmom2 : moment2 (s + u + 2) (support3Weight 0 (s + 1) (s + u + 2) ((u + 1) * sC) ((s + u + 2) * sB) ((s + 1) * sA)) = (s + 1) * (s + u + 2) * (u + 1) * M2 := by
      have hid : (s + 1) * s * ((s + u + 2) * sB) +
          (s + u + 2) * (s + u + 1) * ((s + 1) * sA) =
          (s + 1) * (s + u + 2) * (u + 1) * M2 := by grind
      have e1 : s + 1 - 1 = s := by omega
      have e2 : s + u + 2 - 1 = s + u + 1 := by omega
      unfold moment2
      rw [sumRange_congr (fun j hj => by rw [hw j hj])]
      rw [sumRange_support3 (g := fun j => j * (j - 1)) hab hac hbc ha0 hb1 hc2]
      simp only [e1, e2, Nat.zero_mul, Nat.zero_add]
      exact hid
    have htail : tailMass (s + u + 2) (s + 1) (support3Weight 0 (s + 1) (s + u + 2) ((u + 1) * sC) ((s + u + 2) * sB) ((s + 1) * sA)) = (s + u + 2) * sB + (s + 1) * sA := by
      have hcong : ∀ j, j < s + u + 2 + 1 →
          (if s + 1 ≤ j then weightNat (s + u + 2) (support3Weight 0 (s + 1) (s + u + 2) ((u + 1) * sC) ((s + u + 2) * sB) ((s + 1) * sA)) j else 0) =
            (if s + 1 ≤ j then (1 : Nat) else 0) *
              (if j = 0 then (u + 1) * sC
               else if j = s + 1 then (s + u + 2) * sB
               else if j = s + u + 2 then (s + 1) * sA else 0) := by
        intro j hj
        rw [hw j hj]
        by_cases hle : s + 1 ≤ j <;> simp [hle]
      unfold tailMass
      rw [sumRange_congr hcong]
      rw [sumRange_support3 (g := fun j => if s + 1 ≤ j then 1 else 0)
        hab hac hbc ha0 hb1 hc2]
      have e0 : ¬(s + 1 ≤ 0) := by omega
      have e2 : s + 1 ≤ s + u + 2 := by omega
      simp [e0, e2]
    refine ⟨support3Weight 0 (s + 1) (s + u + 2) ((u + 1) * sC) ((s + u + 2) * sB) ((s + 1) * sA), ?_, ?_, ?_, ?_⟩
    · simp only [hsub]
      exact htot
    · simp only [hsub]
      exact hmom1
    · simp only [hsub]
      exact hmom2
    · simp only [hsub, show (s + 1) + (s + u + 2) - 1 = 2 * s + u + 2 from by omega]
      rw [htail, hmom2, hmom1]
      grind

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
  constructor
  · intro r a b hr ha hb
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hb)
    have hc0 : 0 < c := by omega
    have hka : (2 * r + 1) * a ≤ b * (r + 1) := by
      have e : b * (r + 1) = (2 * r + 1) * a + (a + c * r + c) := by
        rw [hc]; grind
      omega
    obtain ⟨w0, hw0⟩ := Nat.exists_eq_add_of_le hka
    have hw : ∀ j, j < 2 * r + 1 + 1 →
        weightNat (2 * r + 1) (support2Weight 0 (r + 1) w0 ((2 * r + 1) * a)) j =
          (if j = 0 then w0 else if j = r + 1 then (2 * r + 1) * a else 0) := by
      intro j hj
      simp [weightNat, support2Weight, hj]
    have hab : (0 : Nat) ≠ r + 1 := by omega
    have h0bound : (0 : Nat) < 2 * r + 1 + 1 := by omega
    have hb1 : r + 1 < 2 * r + 1 + 1 := by omega
    have htot : totalMass (2 * r + 1)
        (support2Weight 0 (r + 1) w0 ((2 * r + 1) * a)) = b * (r + 1) := by
      unfold totalMass
      rw [sumRange_congr hw]
      have h := sumRange_support2 (x := w0) (y := (2 * r + 1) * a) (g := fun _ => 1)
        hab h0bound hb1
      simp only [Nat.one_mul] at h
      rw [h]
      omega
    have hmom1 : moment1 (2 * r + 1)
        (support2Weight 0 (r + 1) w0 ((2 * r + 1) * a)) = (2 * r + 1) * a * (r + 1) := by
      unfold moment1
      rw [sumRange_congr (fun j hj => by rw [hw j hj])]
      rw [sumRange_support2 (g := fun j => j) hab h0bound hb1]
      simp only [Nat.zero_mul, Nat.zero_add]
      grind
    have hmom2 : moment2 (2 * r + 1)
        (support2Weight 0 (r + 1) w0 ((2 * r + 1) * a)) = (2 * r + 1) * r * a * (r + 1) := by
      unfold moment2
      rw [sumRange_congr (fun j hj => by rw [hw j hj])]
      rw [sumRange_support2 (g := fun j => j * (j - 1)) hab h0bound hb1]
      simp only [Nat.add_sub_cancel, Nat.zero_mul, Nat.zero_add]
      grind
    have htail : tailMass (2 * r + 1) (r + 1)
        (support2Weight 0 (r + 1) w0 ((2 * r + 1) * a)) = (2 * r + 1) * a := by
      have hcong : ∀ j, j < 2 * r + 1 + 1 →
          (if r + 1 ≤ j then
            weightNat (2 * r + 1) (support2Weight 0 (r + 1) w0 ((2 * r + 1) * a)) j else 0) =
            (if r + 1 ≤ j then (1 : Nat) else 0) *
              (if j = 0 then w0 else if j = r + 1 then (2 * r + 1) * a else 0) := by
        intro j hj
        rw [hw j hj]
        by_cases hle : r + 1 ≤ j <;> simp [hle]
      unfold tailMass
      rw [sumRange_congr hcong]
      rw [sumRange_support2 (g := fun j => if r + 1 ≤ j then 1 else 0) hab h0bound hb1]
      have e0 : ¬(r + 1 ≤ 0) := by omega
      simp [e0]
    refine ⟨support2Weight 0 (r + 1) w0 ((2 * r + 1) * a), htot, hmom1, hmom2, htail, ?_, ?_⟩
    · rw [htot, htail]
      have e : b * ((2 * r + 1) * a) = a * (b * (r + 1)) + a * b * r := by grind
      have hpos : 0 < a * b * r := Nat.mul_pos (Nat.mul_pos ha0 hb0) (by omega)
      omega
    · intro u D' M1' huT hu1 hu2 hmean
      have hthm2 := discrete_moment_upper_high_corr (2 * r + 1) (r + 1)
        (by omega) (by omega) (by omega) u
      rw [hu2, hu1, show (r + 1) + (2 * r + 1) - 1 = 3 * r + 1 from by omega] at hthm2
      have hstep1 : (r + 1) * (2 * r + 1) * tailMass (2 * r + 1) (r + 1) u ≤
          (r + 1) * M1' := by
        have e : (3 * r + 1) * M1' = (2 * r) * M1' + (r + 1) * M1' := by grind
        omega
      have hm := Nat.mul_le_mul_right b hstep1
      have eL : ((r + 1) * (2 * r + 1) * tailMass (2 * r + 1) (r + 1) u) * b =
          ((r + 1) * (2 * r + 1)) * (tailMass (2 * r + 1) (r + 1) u * b) := by grind
      have eR : ((r + 1) * M1') * b = ((r + 1) * (2 * r + 1)) * (a * D') := by
        calc ((r + 1) * M1') * b = (r + 1) * (M1' * b) := by grind
          _ = (r + 1) * ((2 * r + 1) * a * D') := by rw [hmean]
          _ = ((r + 1) * (2 * r + 1)) * (a * D') := by grind
      rw [eL, eR] at hm
      exact Nat.le_of_mul_le_mul_left hm (Nat.mul_pos (by omega) (by omega))
  · refine ⟨support4Weight 0 1 2 3 7 6 12 0, by decide, by decide, by decide, by decide,
      by decide, by decide⟩

theorem three_judge_identities (w : Fin 4 -> Nat) :
    2 * (w 1 + w 2) + moment2 3 w = 2 * moment1 3 w ∧
    6 * w 3 ≤ moment2 3 w ∧
    2 * w 3 + 2 * moment1 3 w ≤ 2 * totalMass 3 w + moment2 3 w := by
  have htot : totalMass 3 w = w 0 + w 1 + w 2 + w 3 := by
    simp [totalMass, sumRange, weightNat]
  have hm1 : moment1 3 w = w 1 + 2 * w 2 + 3 * w 3 := by
    simp [moment1, sumRange, weightNat]
  have hm2 : moment2 3 w = 2 * w 2 + 6 * w 3 := by
    simp [moment2, sumRange, weightNat]
  refine ⟨?_, ?_, ?_⟩ <;> omega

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
  refine ⟨three_judge_identities, ?_, ?_, ?_, ?_, ?_⟩
  · intro lamNum lamDen w hpeak hpos hlam
    obtain ⟨hid, h6, _⟩ := three_judge_identities w
    have hdis2 : 2 * (w 1 + w 2) = moment1 3 w := by omega
    have h6' : 6 * w 3 ≤ moment1 3 w := by omega
    have hA : (6 * w 3) * lamDen ≤ lamDen * moment1 3 w := by
      calc (6 * w 3) * lamDen ≤ moment1 3 w * lamDen :=
            Nat.mul_le_mul_right lamDen h6'
        _ = lamDen * moment1 3 w := Nat.mul_comm _ _
    have hB : (3 * lamNum) * moment1 3 w < (2 * lamDen) * moment1 3 w :=
      (Nat.mul_lt_mul_right hpos).mpr hlam
    have key : 3 * (2 * (lamDen * w 3 + lamNum * (w 1 + w 2))) <
        3 * (lamDen * moment1 3 w) := by
      have eL : 3 * (2 * (lamDen * w 3 + lamNum * (w 1 + w 2))) =
          ((6 * w 3) * lamDen) + (3 * lamNum) * moment1 3 w := by
        calc 3 * (2 * (lamDen * w 3 + lamNum * (w 1 + w 2)))
            = (6 * w 3) * lamDen + 3 * (2 * (lamNum * (w 1 + w 2))) := by grind
          _ = (6 * w 3) * lamDen + (3 * lamNum) * (2 * (w 1 + w 2)) := by grind
          _ = (6 * w 3) * lamDen + (3 * lamNum) * moment1 3 w := by rw [hdis2]
      have eR : 3 * (lamDen * moment1 3 w) =
          lamDen * moment1 3 w + (2 * lamDen) * moment1 3 w := by grind
      rw [eL, eR]
      omega
    exact Nat.lt_of_mul_lt_mul_left key
  · intro lamNum lamDen w hpeak hpos hlam
    obtain ⟨hid, h6, _⟩ := three_judge_identities w
    have hdis2 : 2 * (w 1 + w 2) = moment1 3 w := by omega
    have h6' : 6 * w 3 ≤ moment1 3 w := by omega
    have hA : (6 * w 3) * lamDen ≤ lamDen * moment1 3 w := by
      calc (6 * w 3) * lamDen ≤ moment1 3 w * lamDen :=
            Nat.mul_le_mul_right lamDen h6'
        _ = lamDen * moment1 3 w := Nat.mul_comm _ _
    have hB : (3 * lamNum) * moment1 3 w < lamDen * moment1 3 w :=
      (Nat.mul_lt_mul_right hpos).mpr hlam
    have key : 2 * (3 * (lamDen * w 3 + lamNum * (w 1 + w 2))) <
        2 * (lamDen * moment1 3 w) := by
      have eL : 2 * (3 * (lamDen * w 3 + lamNum * (w 1 + w 2))) =
          ((6 * w 3) * lamDen) + (3 * lamNum) * moment1 3 w := by
        calc 2 * (3 * (lamDen * w 3 + lamNum * (w 1 + w 2)))
            = (6 * w 3) * lamDen + 2 * (3 * (lamNum * (w 1 + w 2))) := by grind
          _ = (6 * w 3) * lamDen + (3 * lamNum) * (2 * (w 1 + w 2)) := by grind
          _ = (6 * w 3) * lamDen + (3 * lamNum) * moment1 3 w := by rw [hdis2]
      rw [eL]
      omega
    exact Nat.lt_of_mul_lt_mul_left key
  · refine ⟨support3Weight 0 1 3 0 3 1, by decide, by decide, by decide, by decide⟩
  · intro w
    constructor
    · unfold contra1Mass judge1FalseMass
      apply sumRange_mono
      intro j _
      by_cases h1 : j % 2 = 1 ∧ (j / 2) % 2 = 1
      · have h2 : (j / 2) % 2 = 1 := h1.2
        simp [h1, h2]
      · simp [h1]
    · unfold contra2Mass judge2FalseMass
      apply sumRange_mono
      intro j _
      by_cases h1 : (j / 4) % 2 = 1 ∧ (j / 8) % 2 = 1
      · have h2 : (j / 8) % 2 = 1 := h1.2
        simp [h1, h2]
      · simp [h1]
  · intro D pT pF qF hT hle hC
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hle
    have hle2 : 2 * pF - qF ≤ D := by omega
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hle2
    have hw : ∀ j, j < 16 →
        weightNat 15 (support4Weight 0 2 8 10 y x x qF) j =
          (if j = 0 then y else if j = 2 then x else if j = 8 then x else
            if j = 10 then qF else 0) := by
      intro j hj
      simp [weightNat, support4Weight, hj]
    have d02 : (0 : Nat) ≠ 2 := by omega
    have d08 : (0 : Nat) ≠ 8 := by omega
    have d010 : (0 : Nat) ≠ 10 := by omega
    have d28 : (2 : Nat) ≠ 8 := by omega
    have d210 : (2 : Nat) ≠ 10 := by omega
    have d810 : (8 : Nat) ≠ 10 := by omega
    have b0 : (0 : Nat) < 16 := by omega
    have b2 : (2 : Nat) < 16 := by omega
    have b8 : (8 : Nat) < 16 := by omega
    have b10 : (10 : Nat) < 16 := by omega
    have htot : totalMass 15 (support4Weight 0 2 8 10 y x x qF) = D := by
      unfold totalMass
      rw [sumRange_congr hw]
      have h := sumRange_support4 (x := y) (y := x) (z := x) (u := qF) (g := fun _ => 1)
        d02 d08 d010 d28 d210 d810 b0 b2 b8 b10
      simp only [Nat.one_mul] at h
      rw [h]
      omega
    have hcontra1 : contra1Mass (support4Weight 0 2 8 10 y x x qF) = 0 := by
      have hcong : ∀ j, j < 16 →
          (if j % 2 = 1 ∧ (j / 2) % 2 = 1 then
            weightNat 15 (support4Weight 0 2 8 10 y x x qF) j else 0) =
            (if j % 2 = 1 ∧ (j / 2) % 2 = 1 then (1 : Nat) else 0) *
              (if j = 0 then y else if j = 2 then x else if j = 8 then x else
                if j = 10 then qF else 0) := by
        intro j hj
        rw [hw j hj]
        by_cases hc : j % 2 = 1 ∧ (j / 2) % 2 = 1 <;> simp [hc]
      unfold contra1Mass
      rw [sumRange_congr hcong]
      rw [sumRange_support4 (g := fun j => if j % 2 = 1 ∧ (j / 2) % 2 = 1 then 1 else 0)
        d02 d08 d010 d28 d210 d810 b0 b2 b8 b10]
      simp
    have hcontra2 : contra2Mass (support4Weight 0 2 8 10 y x x qF) = 0 := by
      have hcong : ∀ j, j < 16 →
          (if (j / 4) % 2 = 1 ∧ (j / 8) % 2 = 1 then
            weightNat 15 (support4Weight 0 2 8 10 y x x qF) j else 0) =
            (if (j / 4) % 2 = 1 ∧ (j / 8) % 2 = 1 then (1 : Nat) else 0) *
              (if j = 0 then y else if j = 2 then x else if j = 8 then x else
                if j = 10 then qF else 0) := by
        intro j hj
        rw [hw j hj]
        by_cases hc : (j / 4) % 2 = 1 ∧ (j / 8) % 2 = 1 <;> simp [hc]
      unfold contra2Mass
      rw [sumRange_congr hcong]
      rw [sumRange_support4 (g := fun j => if (j / 4) % 2 = 1 ∧ (j / 8) % 2 = 1 then 1 else 0)
        d02 d08 d010 d28 d210 d810 b0 b2 b8 b10]
      simp
    have hj1 : judge1FalseMass (support4Weight 0 2 8 10 y x x qF) = pF := by
      have hcong : ∀ j, j < 16 →
          (if (j / 2) % 2 = 1 then
            weightNat 15 (support4Weight 0 2 8 10 y x x qF) j else 0) =
            (if (j / 2) % 2 = 1 then (1 : Nat) else 0) *
              (if j = 0 then y else if j = 2 then x else if j = 8 then x else
                if j = 10 then qF else 0) := by
        intro j hj
        rw [hw j hj]
        by_cases hc : (j / 2) % 2 = 1 <;> simp [hc]
      unfold judge1FalseMass
      rw [sumRange_congr hcong]
      rw [sumRange_support4 (g := fun j => if (j / 2) % 2 = 1 then 1 else 0)
        d02 d08 d010 d28 d210 d810 b0 b2 b8 b10]
      simp
      omega
    have hj2 : judge2FalseMass (support4Weight 0 2 8 10 y x x qF) = pF := by
      have hcong : ∀ j, j < 16 →
          (if (j / 8) % 2 = 1 then
            weightNat 15 (support4Weight 0 2 8 10 y x x qF) j else 0) =
            (if (j / 8) % 2 = 1 then (1 : Nat) else 0) *
              (if j = 0 then y else if j = 2 then x else if j = 8 then x else
                if j = 10 then qF else 0) := by
        intro j hj
        rw [hw j hj]
        by_cases hc : (j / 8) % 2 = 1 <;> simp [hc]
      unfold judge2FalseMass
      rw [sumRange_congr hcong]
      rw [sumRange_support4 (g := fun j => if (j / 8) % 2 = 1 then 1 else 0)
        d02 d08 d010 d28 d210 d810 b0 b2 b8 b10]
      simp
      omega
    have hjoint : jointFalseMass (support4Weight 0 2 8 10 y x x qF) = qF := by
      have hcong : ∀ j, j < 16 →
          (if (j / 2) % 2 = 1 ∧ (j / 8) % 2 = 1 then
            weightNat 15 (support4Weight 0 2 8 10 y x x qF) j else 0) =
            (if (j / 2) % 2 = 1 ∧ (j / 8) % 2 = 1 then (1 : Nat) else 0) *
              (if j = 0 then y else if j = 2 then x else if j = 8 then x else
                if j = 10 then qF else 0) := by
        intro j hj
        rw [hw j hj]
        by_cases hc : (j / 2) % 2 = 1 ∧ (j / 8) % 2 = 1 <;> simp [hc]
      unfold jointFalseMass
      rw [sumRange_congr hcong]
      rw [sumRange_support4
        (g := fun j => if (j / 2) % 2 = 1 ∧ (j / 8) % 2 = 1 then 1 else 0)
        d02 d08 d010 d28 d210 d810 b0 b2 b8 b10]
      simp
    refine ⟨support4Weight 0 2 8 10 y x x qF, htot, hcontra1, hcontra2, hj1, hj2, hjoint⟩

end CorrelatedJudges
