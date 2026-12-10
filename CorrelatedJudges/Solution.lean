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

def sumRangeInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumRangeInt f n + f n

theorem sumRangeInt_congr {f g : Nat → Int} {n : Nat} (h : ∀ j, j < n → f j = g j) :
    sumRangeInt f n = sumRangeInt g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRangeInt]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem sumRangeInt_add_apply {f g : Nat → Int} {n : Nat} :
    sumRangeInt (fun j => f j + g j) n = sumRangeInt f n + sumRangeInt g n := by
  induction n with
  | zero => simp [sumRangeInt]
  | succ n ih => simp only [sumRangeInt]; rw [ih]; grind

theorem sumRangeInt_const_mul {f : Nat → Int} {c : Int} {n : Nat} :
    sumRangeInt (fun j => c * f j) n = c * sumRangeInt f n := by
  induction n with
  | zero => simp [sumRangeInt]
  | succ n ih => simp only [sumRangeInt]; rw [ih]; grind

theorem sumRangeInt_mono {f g : Nat → Int} {n : Nat} (h : ∀ j, j < n → f j ≤ g j) :
    sumRangeInt f n ≤ sumRangeInt g n := by
  induction n with
  | zero => simp [sumRangeInt]
  | succ n ih =>
    simp only [sumRangeInt]
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumRangeInt_split (f : Nat → Int) (a b : Nat) :
    sumRangeInt f (a + b) = sumRangeInt f a + sumRangeInt (fun j => f (a + j)) b := by
  induction b with
  | zero => simp [sumRangeInt]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    simp only [sumRangeInt]
    rw [ih]; grind

theorem sumRangeInt_shift_zero (f : Nat → Int) (n : Nat) :
    sumRangeInt f (n + 1) = f 0 + sumRangeInt (fun j => f (j + 1)) n := by
  induction n with
  | zero => simp [sumRangeInt]
  | succ n ih =>
    have hL : sumRangeInt f (n + 1 + 1) = sumRangeInt f (n + 1) + f (n + 1) := rfl
    rw [hL, ih]
    have h : sumRangeInt (fun j => f (j + 1)) (n + 1) =
        sumRangeInt (fun j => f (j + 1)) n + f (n + 1) := rfl
    rw [h]; grind

theorem sumRangeInt_reverse (f : Nat → Int) (n : Nat) :
    sumRangeInt f n = sumRangeInt (fun j => f (n - 1 - j)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hL : sumRangeInt f (n + 1) = sumRangeInt f n + f n := rfl
    rw [hL, ih]
    rw [sumRangeInt_shift_zero (fun j => f ((n + 1) - 1 - j)) n]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have hcong : sumRangeInt (fun j => f (n - (j + 1))) n =
        sumRangeInt (fun j => f (n - 1 - j)) n := by
      apply sumRangeInt_congr
      intro j hj
      have hj1 : j + 1 ≤ n := hj
      have he : n - (j + 1) = n - 1 - j := by omega
      rw [he]
    rw [hcong]; grind

theorem sumRangeInt_single {a n : Nat} {xv : Int} :
    sumRangeInt (fun j => if j = a then xv else 0) n = if a < n then xv else 0 := by
  induction n with
  | zero => simp [sumRangeInt]
  | succ n ih =>
    simp only [sumRangeInt]
    rw [ih]
    by_cases ha : a < n
    · have h1 : a < n + 1 := Nat.lt_succ_of_lt ha
      have h2 : ¬(n = a) := by omega
      simp [ha, h1, h2]
    · by_cases hna : n = a
      · subst hna; simp [ha]
      · have h1 : ¬(a < n + 1) := by omega
        simp [ha, h1, hna]

theorem sumRangeInt_single_mul {a n : Nat} {xv : Int} (g : Nat → Int) :
    sumRangeInt (fun j => g j * (if j = a then xv else 0)) n =
      if a < n then g a * xv else 0 := by
  have h : ∀ j, j < n → g j * (if j = a then xv else 0) =
      (if j = a then g a * xv else 0) := by
    intro j _
    by_cases hj : j = a
    · subst hj; simp
    · simp [hj]
  rw [sumRangeInt_congr h, sumRangeInt_single]

theorem sumRangeInt_support2 {N a b : Nat} {x y : Int} (hab : a ≠ b) (ha : a < N) (hb : b < N)
    (g : Nat → Int) :
    sumRangeInt (fun j => g j * (if j = a then x else if j = b then y else 0)) N =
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
  rw [sumRangeInt_congr hpoint, sumRangeInt_add_apply, sumRangeInt_single_mul,
    sumRangeInt_single_mul]
  simp [ha, hb]

theorem sumRangeInt_support3 {N a b c : Nat} {x y z : Int} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : a < N) (hb : b < N) (hc : c < N) (g : Nat → Int) :
    sumRangeInt (fun j => g j * (if j = a then x else if j = b then y else
      if j = c then z else 0)) N =
      g a * x + g b * y + g c * z := by
  have hpoint : ∀ j, j < N →
      g j * (if j = a then x else if j = b then y else if j = c then z else 0) =
        ((g j * (if j = a then x else 0)) + (g j * (if j = b then y else 0))) +
          (g j * (if j = c then z else 0)) := by
    intro j _
    by_cases h1 : j = a
    · subst h1; simp [hab, hac]
    · by_cases h2 : j = b
      · subst h2; simp [h1, hbc]
      · by_cases h3 : j = c
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]
  rw [sumRangeInt_congr hpoint, sumRangeInt_add_apply, sumRangeInt_add_apply,
    sumRangeInt_single_mul, sumRangeInt_single_mul, sumRangeInt_single_mul]
  simp [ha, hb, hc]

theorem sumRangeInt_combo {f g h : Nat → Int} {x y z : Int} {n : Nat} :
    sumRangeInt (fun j => x * f j + y * g j + z * h j) n =
      x * sumRangeInt f n + y * sumRangeInt g n + z * sumRangeInt h n := by
  induction n with
  | zero => simp [sumRangeInt]
  | succ n ih =>
    simp only [sumRangeInt]
    rw [ih]; grind

theorem finSum_eq_sumRangeInt (k : Nat) (f : Fin k → Int) :
    finSum k f = sumRangeInt (fun j => if h : j < k then f ⟨j, h⟩ else 0) k := by
  induction k with
  | zero => simp [finSum, sumRangeInt]
  | succ k ih =>
    have hstep : finSum (k + 1) f =
        finSum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩ := rfl
    rw [hstep, ih]
    have hsum : sumRangeInt (fun j => if h : j < k + 1 then f ⟨j, h⟩ else 0) (k + 1) =
        sumRangeInt (fun j => if h : j < k + 1 then f ⟨j, h⟩ else 0) k +
          (if h : k < k + 1 then f ⟨k, h⟩ else 0) := rfl
    rw [hsum]
    have hcong : sumRangeInt (fun j => if h : j < k then
          (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨j, h⟩ else 0) k =
        sumRangeInt (fun j => if h : j < k + 1 then f ⟨j, h⟩ else 0) k := by
      apply sumRangeInt_congr
      intro j hj
      have hj1 : j < k + 1 := Nat.lt_succ_of_lt hj
      simp [hj, hj1]
    rw [hcong]
    simp

theorem finSum_congr {k : Nat} {f g : Fin k → Int} (h : ∀ j, f j = g j) :
    finSum k f = finSum k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : finSum (k + 1) f =
        finSum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩ := rfl
    have hstepg : finSum (k + 1) g =
        finSum k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨k, Nat.lt_succ_self k⟩ := rfl
    rw [hstep, hstepg, ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem finSum_add_apply {k : Nat} {f g : Fin k → Int} :
    finSum k (fun j => f j + g j) = finSum k f + finSum k g := by
  rw [finSum_eq_sumRangeInt, finSum_eq_sumRangeInt, finSum_eq_sumRangeInt]
  rw [← sumRangeInt_add_apply]
  apply sumRangeInt_congr
  intro j hj
  simp [hj]

theorem finSum_const_mul {k : Nat} {f : Fin k → Int} {c : Int} :
    finSum k (fun j => c * f j) = c * finSum k f := by
  rw [finSum_eq_sumRangeInt, finSum_eq_sumRangeInt, ← sumRangeInt_const_mul]
  apply sumRangeInt_congr
  intro j hj
  simp [hj]

theorem finSum_mono {k : Nat} {f g : Fin k → Int} (h : ∀ j, f j ≤ g j) :
    finSum k f ≤ finSum k g := by
  rw [finSum_eq_sumRangeInt, finSum_eq_sumRangeInt]
  apply sumRangeInt_mono
  intro j hj
  simp [hj, h ⟨j, hj⟩]

theorem finSum_combo {k : Nat} {f g h : Fin k → Int} {x y z : Int} :
    finSum k (fun j => x * f j + y * g j + z * h j) =
      x * finSum k f + y * finSum k g + z * finSum k h := by
  rw [finSum_eq_sumRangeInt, finSum_eq_sumRangeInt, finSum_eq_sumRangeInt, finSum_eq_sumRangeInt,
    ← sumRangeInt_combo]
  apply sumRangeInt_congr
  intro j hj
  simp [hj]

theorem finSum_pair_split {m : Nat} (w : Fin (2 * m + 2) → Int) (g : Nat → Int) :
    finSum (2 * m + 2) (fun t => g t.val * w t) =
      finSum (m + 1) (fun j => g (m + 1 + j.val) * w ⟨m + 1 + j.val, by omega⟩ +
        g (m - j.val) * w ⟨m - j.val, by omega⟩) := by
  rw [finSum_eq_sumRangeInt, finSum_eq_sumRangeInt]
  have hsplit := sumRangeInt_split (fun t => if h : t < 2 * m + 2 then g t * w ⟨t, h⟩ else 0)
    (m + 1) (m + 1)
  have hlen : (m + 1) + (m + 1) = 2 * m + 2 := by omega
  rw [hlen, sumRangeInt_reverse (fun t => if h : t < 2 * m + 2 then g t * w ⟨t, h⟩ else 0) (m + 1)] at hsplit
  rw [hsplit, ← sumRangeInt_add_apply]
  apply sumRangeInt_congr
  intro j hj
  have hj2 : j < 2 * m + 2 := by omega
  have h1 : m + 1 + j < 2 * m + 2 := by omega
  have h2 : m - j < 2 * m + 2 := by omega
  have h3 : (m + 1) - 1 - j = m - j := by omega
  simp only [hj, dif_pos, h1]
  rw [h3, dif_pos h2]; grind

theorem two_mul_binom2_nat : ∀ k : Nat, 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hident : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; grind
    have hgoal : (k + 1) * ((k + 1) - 1) = (k + 1) * k := by simp
    rw [hgoal, hident, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    omega

theorem two_binom2 (k : Nat) : 2 * binom2 k = (k : Int) * ((k : Int) - 1) := by
  cases k with
  | zero => simp [binom2]
  | succ k =>
    have h := two_mul_binom2_nat (k + 1)
    unfold binom2
    have hcast : (2 : Int) * (((k + 1) * ((k + 1) - 1) / 2 : Nat) : Int) =
        (((k + 1) * ((k + 1) - 1) : Nat) : Int) := by
      show (((2 : Nat) : Int)) * (((k + 1) * ((k + 1) - 1) / 2 : Nat) : Int) =
        (((k + 1) * ((k + 1) - 1) : Nat) : Int)
      rw [← Int.natCast_mul, h]
    show (2 : Int) * (((k + 1) * ((k + 1) - 1) / 2 : Nat) : Int) =
      (((k + 1) : Nat) : Int) * ((((k + 1) : Nat) : Int) - 1)
    rw [hcast]
    simp only [Nat.add_sub_cancel, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
    grind

theorem binom2_nonneg (k : Nat) : 0 ≤ binom2 k := by
  unfold binom2
  exact Int.natCast_nonneg _

theorem binom2_mono {r k : Nat} (h : r ≤ k) : binom2 r ≤ binom2 k := by
  have hnat : r * (r - 1) / 2 ≤ k * (k - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))
  unfold binom2
  exact Int.ofNat_le.mpr hnat

def pt2Weight {N : Nat} (a b : Nat) (x y : Int) : Fin N → Int :=
  fun j => if j.val = a then x else if j.val = b then y else 0

def pt3Weight {N : Nat} (a b c : Nat) (x y z : Int) : Fin N → Int :=
  fun j => if j.val = a then x else if j.val = b then y else if j.val = c then z else 0

theorem finSum_pt2 {N a b : Nat} {x y : Int} (hab : a ≠ b) (ha : a < N) (hb : b < N)
    (g : Nat → Int) :
    finSum N (fun j => g j.val * pt2Weight a b x y j) = g a * x + g b * y := by
  rw [finSum_eq_sumRangeInt]
  have hcong : sumRangeInt (fun j => if h : j < N then g j * pt2Weight a b x y ⟨j, h⟩ else 0) N =
      sumRangeInt (fun j => g j * (if j = a then x else if j = b then y else 0)) N := by
    apply sumRangeInt_congr
    intro j hj
    simp [hj, pt2Weight]
  rw [hcong]
  exact sumRangeInt_support2 hab ha hb g

theorem finSum_pt3 {N a b c : Nat} {x y z : Int} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a < N) (hb : b < N) (hc : c < N) (g : Nat → Int) :
    finSum N (fun j => g j.val * pt3Weight a b c x y z j) = g a * x + g b * y + g c * z := by
  rw [finSum_eq_sumRangeInt]
  have hcong : sumRangeInt (fun j => if h : j < N then g j * pt3Weight a b c x y z ⟨j, h⟩ else 0) N =
      sumRangeInt (fun j => g j * (if j = a then x else if j = b then y else
        if j = c then z else 0)) N := by
    apply sumRangeInt_congr
    intro j hj
    simp [hj, pt3Weight]
  rw [hcong]
  exact sumRangeInt_support3 hab hac hbc ha hb hc g

theorem pt3Weight_at_left {N a b c : Nat} {x y z : Int} (j : Fin N) (h : j.val = a) :
    pt3Weight a b c x y z j = x := by simp [pt3Weight, h]

theorem pt3Weight_at_mid {N a b c : Nat} {x y z : Int} (j : Fin N) (h : j.val = b)
    (hb : b ≠ a) :
    pt3Weight a b c x y z j = y := by
  have h1 : j.val ≠ a := by rw [h]; exact hb
  simp [pt3Weight, h, h1, hb]

theorem pt3Weight_at_right {N a b c : Nat} {x y z : Int} (j : Fin N) (h : j.val = c)
    (hc1 : c ≠ a) (hc2 : c ≠ b) :
    pt3Weight a b c x y z j = z := by
  have h1 : j.val ≠ a := by rw [h]; exact hc1
  have h2 : j.val ≠ b := by rw [h]; exact hc2
  simp [pt3Weight, h, h1, h2, hc1, hc2]

theorem pt3Weight_of_ne {N a b c : Nat} {x y z : Int} (j : Fin N)
    (h1 : j.val ≠ a) (h2 : j.val ≠ b) (h3 : j.val ≠ c) :
    pt3Weight a b c x y z j = 0 := by simp [pt3Weight, h1, h2, h3]

theorem finSum_ge_two_terms {N : Nat} (f : Fin N → Int) {i j : Nat}
    (hi : i < N) (hj : j < N) (hij : i ≠ j) (hf : ∀ k, 0 ≤ f k) :
    f ⟨i, hi⟩ + f ⟨j, hj⟩ ≤ finSum N f := by
  rw [finSum_eq_sumRangeInt]
  have hmono : sumRangeInt (fun t => if t = i then f ⟨i, hi⟩ else if t = j then f ⟨j, hj⟩ else 0) N ≤
      sumRangeInt (fun t => if h : t < N then f ⟨t, h⟩ else 0) N := by
    apply sumRangeInt_mono
    intro t ht
    by_cases ht1 : t = i
    · subst ht1; simp [ht]
    · by_cases ht2 : t = j
      · subst ht2; simp [ht, ht1]
      · simp [ht, ht1, ht2, hf ⟨t, ht⟩]
  have hsum : sumRangeInt (fun t => if t = i then f ⟨i, hi⟩ else if t = j then f ⟨j, hj⟩ else 0) N =
      f ⟨i, hi⟩ + f ⟨j, hj⟩ := by
    have hcong : sumRangeInt (fun t => if t = i then f ⟨i, hi⟩ else if t = j then f ⟨j, hj⟩ else 0) N =
        sumRangeInt (fun t => (fun _ => 1) t * (if t = i then f ⟨i, hi⟩ else
          if t = j then f ⟨j, hj⟩ else 0)) N := by
      apply sumRangeInt_congr
      intro t _
      simp
    rw [hcong, sumRangeInt_support2 hij hi hj (fun _ => 1)]
    simp
  omega

theorem quad_nonneg_int (u k : Nat) :
    0 ≤ ((k : Int) - (u : Int)) * (((k : Int) - (u : Int)) - 1) := by
  by_cases h : k ≤ u
  · have heq : ((k : Int) - (u : Int)) * (((k : Int) - (u : Int)) - 1) =
        ((u : Int) - (k : Int)) * (((u : Int) - (k : Int)) + 1) := by grind
    rw [heq]
    apply Int.mul_nonneg <;> omega
  · apply Int.mul_nonneg <;> omega

theorem cast_low_coeff_eq {u r : Nat} (h : u + 1 ≤ r) :
    (((r - u) * (r - u - 1) : Nat) : Int) =
      ((r : Int) - (u : Int)) * (((r : Int) - (u : Int)) - 1) := by
  have e1 : (((r - u) : Nat) : Int) = (r : Int) - (u : Int) :=
    Int.natCast_sub (by omega)
  have e2 : (((r - u - 1) : Nat) : Int) = ((r : Int) - (u : Int)) - 1 := by
    have he : r - u - 1 = r - (u + 1) := by omega
    rw [he, Int.natCast_sub (by omega : u + 1 ≤ r)]
    simp only [Int.natCast_add, Int.natCast_one]
    grind
  rw [Int.natCast_mul, e1, e2]

theorem quad_mono_int {u r k : Nat} (hu : u < r) (hk : r ≤ k) :
    (((r - u) * (r - u - 1) : Nat) : Int) ≤
      ((k : Int) - (u : Int)) * (((k : Int) - (u : Int)) - 1) := by
  have hcast := cast_low_coeff_eq (u := u) (r := r) (by omega)
  rw [hcast]
  have hdiff : ((k : Int) - (u : Int)) * (((k : Int) - (u : Int)) - 1) -
      ((r : Int) - (u : Int)) * (((r : Int) - (u : Int)) - 1) =
      ((k : Int) - (r : Int)) * (((k : Int) + (r : Int)) - 2 * (u : Int) - 1) := by grind
  have hnn : 0 ≤ ((k : Int) - (r : Int)) * (((k : Int) + (r : Int)) - 2 * (u : Int) - 1) := by
    apply Int.mul_nonneg <;> omega
  omega

theorem high_poly_eq (n r k : Nat) :
    ((n : Int) + (r : Int) - 1) * (k : Int) - 2 * binom2 k =
      (k : Int) * (((n : Int) + (r : Int)) - (k : Int)) := by
  have h2 := two_binom2 k
  grind

theorem low_poly_eq (u k : Nat) :
    2 * binom2 k - 2 * (u : Int) * (k : Int) + (u : Int) * ((u : Int) + 1) =
      ((k : Int) - (u : Int)) * (((k : Int) - (u : Int)) - 1) := by
  have h2 := two_binom2 k
  grind

theorem tail_mul_finSum {n r : Nat} (w : Fin (n + 1) → Int) (C : Int) :
    C * tailMass r w = finSum (n + 1) (fun k => C * (if r ≤ k.val then w k else 0)) := by
  unfold tailMass
  rw [← finSum_const_mul]

theorem low_rhs_finSum {n : Nat} (w : Fin (n + 1) → Int) (u : Nat) (D S1 S2 : Int)
    (hD : totalMass w = D) (hS1 : momentS1 w = S1) (hS2 : momentS2 w = S2) :
    2 * S2 - 2 * (u : Int) * S1 + (u : Int) * ((u : Int) + 1) * D =
      finSum (n + 1) (fun k => (2 * binom2 k.val - 2 * (u : Int) * (k.val : Int) +
        (u : Int) * ((u : Int) + 1)) * w k) := by
  have hrewrite : 2 * S2 - 2 * (u : Int) * S1 + (u : Int) * ((u : Int) + 1) * D =
      2 * momentS2 w + (-2 * (u : Int)) * momentS1 w +
        ((u : Int) * ((u : Int) + 1)) * totalMass w := by
    rw [hD, hS1, hS2]; grind
  rw [hrewrite]
  unfold totalMass momentS1 momentS2
  rw [← finSum_combo (x := (2 : Int)) (y := (-2 * (u : Int))) (z := (u : Int) * ((u : Int) + 1))]
  apply finSum_congr
  intro k
  grind

theorem high_rhs_finSum {n r : Nat} (w : Fin (n + 1) → Int) (D S1 S2 : Int)
    (hD : totalMass w = D) (hS1 : momentS1 w = S1) (hS2 : momentS2 w = S2) :
    (((n : Int) + (r : Int) - 1) * S1 - 2 * S2) =
      finSum (n + 1) (fun k => (((n : Int) + (r : Int) - 1) * (k.val : Int) -
        2 * binom2 k.val) * w k) := by
  have hrewrite : (((n : Int) + (r : Int) - 1) * S1 - 2 * S2) =
      (((n : Int) + (r : Int) - 1)) * momentS1 w + (-2 : Int) * momentS2 w +
        (0 : Int) * totalMass w := by
    rw [hS1, hS2]; grind
  rw [hrewrite]
  unfold totalMass momentS1 momentS2
  rw [← finSum_combo (x := (((n : Int) + (r : Int) - 1))) (y := (-2 : Int)) (z := (0 : Int))]
  apply finSum_congr
  intro k
  grind

theorem low_pointwise {n r u : Nat} (hu : u + 1 < r) (w : Fin (n + 1) → Int)
    (hw : ∀ k, 0 ≤ w k) (k : Fin (n + 1)) :
    (((r - u) * (r - u - 1) : Nat) : Int) * (if r ≤ k.val then w k else 0) ≤
      (2 * binom2 k.val - 2 * (u : Int) * (k.val : Int) +
        (u : Int) * ((u : Int) + 1)) * w k := by
  rw [low_poly_eq]
  by_cases hk : r ≤ k.val
  · simp only [hk, ite_true]
    exact Int.mul_le_mul_of_nonneg_right (quad_mono_int (by omega) hk) (hw k)
  · simp [hk]
    have hnn := Int.mul_nonneg (quad_nonneg_int u k.val) (hw k)
    omega

theorem high_pointwise {n r : Nat} (hrn : r ≤ n) (w : Fin (n + 1) → Int)
    (hw : ∀ k, 0 ≤ w k) (k : Fin (n + 1)) :
    (((r * n) : Nat) : Int) * (if r ≤ k.val then w k else 0) ≤
      (((n : Int) + (r : Int) - 1) * (k.val : Int) - 2 * binom2 k.val) * w k := by
  rw [high_poly_eq]
  have hklen : k.val ≤ n := by omega
  by_cases hk : r ≤ k.val
  · simp only [hk, ite_true]
    apply Int.mul_le_mul_of_nonneg_right _ (hw k)
    have hcast : (((r * n) : Nat) : Int) = (r : Int) * (n : Int) := Int.natCast_mul _ _
    rw [hcast]
    have hdiff : (k.val : Int) * (((n : Int) + (r : Int)) - (k.val : Int)) -
        (r : Int) * (n : Int) =
        ((k.val : Int) - (r : Int)) * ((n : Int) - (k.val : Int)) := by grind
    have hnn : 0 ≤ ((k.val : Int) - (r : Int)) * ((n : Int) - (k.val : Int)) := by
      apply Int.mul_nonneg <;> omega
    omega
  · simp [hk]
    have hnn : 0 ≤ (k.val : Int) * (((n : Int) + (r : Int)) - (k.val : Int)) * w k := by
      apply Int.mul_nonneg _ (hw k)
      apply Int.mul_nonneg <;> omega
    omega

theorem low_pointwise_eq {n r u : Nat} (hu : u + 1 < r) (w : Fin (n + 1) → Int)
    (hsupp : ∀ k : Fin (n + 1), k.val ≠ u → k.val ≠ u + 1 → k.val ≠ r → w k = 0)
    (k : Fin (n + 1)) :
    (((r - u) * (r - u - 1) : Nat) : Int) * (if r ≤ k.val then w k else 0) =
      (2 * binom2 k.val - 2 * (u : Int) * (k.val : Int) +
        (u : Int) * ((u : Int) + 1)) * w k := by
  rw [low_poly_eq]
  by_cases hwk : w k = 0
  · simp [hwk]
  · have hcases : k.val = u ∨ k.val = u + 1 ∨ k.val = r := by
      by_cases h1 : k.val = u
      · exact Or.inl h1
      · by_cases h2 : k.val = u + 1
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : k.val = r
          · exact Or.inr (Or.inr h3)
          · exfalso; exact hwk (hsupp k h1 h2 h3)
    rcases hcases with h | h | h
    · have htail : ¬(r ≤ k.val) := by omega
      have hf : ((k.val : Int) - (u : Int)) = 0 := by simp [h]
      simp [htail, hf]
    · have htail : ¬(r ≤ k.val) := by omega
      have hkcast : (k.val : Int) = (u : Int) + 1 := by
        rw [h]; simp
      have hf : (((k.val : Int) - (u : Int)) - 1) = 0 := by omega
      simp [htail, hf]
    · have htail : r ≤ k.val := by omega
      have hkcast : (k.val : Int) = (r : Int) := by rw [h]
      have hC := cast_low_coeff_eq (u := u) (r := r) (by omega)
      simp only [htail, ite_true]
      rw [hkcast, hC]

theorem high_pointwise_eq {n r : Nat} (hr : 1 ≤ r) (hrn : r ≤ n) (w : Fin (n + 1) → Int)
    (hsupp : ∀ k : Fin (n + 1), k.val ≠ 0 → k.val ≠ r → k.val ≠ n → w k = 0)
    (k : Fin (n + 1)) :
    (((r * n) : Nat) : Int) * (if r ≤ k.val then w k else 0) =
      (((n : Int) + (r : Int) - 1) * (k.val : Int) - 2 * binom2 k.val) * w k := by
  rw [high_poly_eq]
  by_cases hwk : w k = 0
  · simp [hwk]
  · have hcases : k.val = 0 ∨ k.val = r ∨ k.val = n := by
      by_cases h1 : k.val = 0
      · exact Or.inl h1
      · by_cases h2 : k.val = r
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : k.val = n
          · exact Or.inr (Or.inr h3)
          · exfalso; exact hwk (hsupp k h1 h2 h3)
    rcases hcases with h | h | h
    · have htail : ¬(r ≤ k.val) := by omega
      have hkcast : (k.val : Int) = 0 := by simp [h]
      simp [htail, hkcast]
    · have htail : r ≤ k.val := by omega
      have hkcast : (k.val : Int) = (r : Int) := by rw [h]
      simp only [htail, ite_true]
      rw [Int.natCast_mul, hkcast]; grind
    · have htail : r ≤ k.val := by omega
      have hkcast : (k.val : Int) = (n : Int) := by rw [h]
      simp only [htail, ite_true]
      rw [Int.natCast_mul, hkcast]; grind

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
  intro n r D S1 S2 w hr hrn hfeas
  obtain ⟨hw, hD, hS1, hS2⟩ := hfeas
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hr2
    rw [tail_mul_finSum, ← hS2]
    unfold momentS2
    apply finSum_mono
    intro k
    by_cases hk : r ≤ k.val
    · simp only [hk, ite_true]
      exact Int.mul_le_mul_of_nonneg_right (binom2_mono hk) (hw k)
    · simp [hk]
      exact Int.mul_nonneg (binom2_nonneg _) (hw k)
  · rw [tail_mul_finSum, ← hS1]
    unfold momentS1
    apply finSum_mono
    intro k
    by_cases hk : r ≤ k.val
    · simp only [hk, ite_true]
      apply Int.mul_le_mul_of_nonneg_right _ (hw k)
      omega
    · simp [hk]
      apply Int.mul_nonneg _ (hw k)
      simp
  · intro u hu
    rw [tail_mul_finSum, low_rhs_finSum w u D S1 S2 hD hS1 hS2]
    apply finSum_mono
    intro k
    exact low_pointwise hu w hw k
  · rw [tail_mul_finSum, high_rhs_finSum w D S1 S2 hD hS1 hS2]
    apply finSum_mono
    intro k
    exact high_pointwise hrn w hw k
  · intro u hu hsupp
    rw [tail_mul_finSum, low_rhs_finSum w u D S1 S2 hD hS1 hS2]
    apply finSum_congr
    intro k
    exact low_pointwise_eq hu w hsupp k
  · intro hsupp
    rw [tail_mul_finSum, high_rhs_finSum w D S1 S2 hD hS1 hS2]
    apply finSum_congr
    intro k
    exact high_pointwise_eq hr hrn w hsupp k

def quadPhi (m : Nat) (l L : Int) (t : Nat) : Int :=
  ((m + 1 : Nat) : Int) * L * (2 * binom2 t) +
    l * (((3 * m + 1) : Nat) : Int) * ((((2 * m : Nat) : Int)) * (t : Int) - 2 * binom2 t)

theorem quadPhi_sum {m : Nat} (l L : Int) (w : Fin (2 * m + 2) → Int) :
    finSum (2 * m + 2) (fun t => quadPhi m l L t.val * w t) =
      ((m + 1 : Nat) : Int) * L * (2 * momentS2 w) +
        l * (((3 * m + 1) : Nat) : Int) *
          (((2 * m : Nat) : Int) * momentS1 w - 2 * momentS2 w) := by
  have hrewrite : ((m + 1 : Nat) : Int) * L * (2 * momentS2 w) +
        l * (((3 * m + 1) : Nat) : Int) *
          (((2 * m : Nat) : Int) * momentS1 w - 2 * momentS2 w) =
      ((((m + 1 : Nat) : Int) * L * 2 - l * (((3 * m + 1) : Nat) : Int) * 2)) * momentS2 w +
        (l * (((3 * m + 1) : Nat) : Int) * ((2 * m : Nat) : Int)) * momentS1 w +
        (0 : Int) * totalMass w := by
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
    grind
  rw [hrewrite]
  unfold totalMass momentS1 momentS2
  rw [← finSum_combo]
  apply finSum_congr
  intro t
  unfold quadPhi
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  grind

theorem quad_coeff_upper {m k : Nat} (l L : Int) (hl : 0 ≤ l) (hk1 : m + 1 ≤ k)
    (hk2 : k ≤ 2 * m + 1) :
    ((m + 1 : Nat) : Int) * (L * (((k * (k - 1)) : Nat) : Int) +
      l * ((((2 * m + 1) * (2 * m)) : Nat) : Int) - l * (((k * (k - 1)) : Nat) : Int)) ≤
    quadPhi m l L k := by
  have h2b := two_binom2 k
  have hcast_a : (((k * (k - 1)) : Nat) : Int) = (k : Int) * ((k : Int) - 1) := by
    rw [Int.natCast_mul, Int.natCast_sub (by omega : 1 ≤ k)]
    simp
  have hcast_Q : ((((2 * m + 1) * (2 * m)) : Nat) : Int) =
      (((2 * m + 1 : Nat) : Int)) * (((2 * m : Nat) : Int)) := Int.natCast_mul _ _
  have hcast_m1 : (((m + 1) : Nat) : Int) = (m : Int) + 1 := by simp
  have hcast_3m1 : (((3 * m + 1) : Nat) : Int) = 3 * (m : Int) + 1 := by simp
  have hcast_2m : (((2 * m : Nat) : Int)) = 2 * (m : Int) := by simp
  have hcast_2m1 : (((2 * m + 1 : Nat) : Int)) = 2 * (m : Int) + 1 := by simp
  have hdiff : quadPhi m l L k -
      ((m + 1 : Nat) : Int) * (L * (((k * (k - 1)) : Nat) : Int) +
        l * ((((2 * m + 1) * (2 * m)) : Nat) : Int) - l * (((k * (k - 1)) : Nat) : Int)) =
      l * (((2 * (m : Int) + 1) - (k : Int)) * (2 * (m : Int) * ((k : Int) - (m : Int) - 1))) := by
    unfold quadPhi
    rw [hcast_a, hcast_Q, hcast_m1, hcast_3m1, hcast_2m, hcast_2m1]
    grind
  have hnn : 0 ≤ l * (((2 * (m : Int) + 1) - (k : Int)) *
      (2 * (m : Int) * ((k : Int) - (m : Int) - 1))) := by
    apply Int.mul_nonneg hl
    apply Int.mul_nonneg _ (Int.mul_nonneg _ _)
    · omega
    · omega
    · omega
  omega

theorem quad_coeff_lower {m t k : Nat} (l L : Int) (hl : 0 ≤ l) (hL : 0 ≤ L)
    (ht : t ≤ m) (hkt : k + t = 2 * m + 1) :
    ((m + 1 : Nat) : Int) * (l * (((((2 * m + 1) * (2 * m)) : Nat) : Int) -
      (((k * (k - 1)) : Nat) : Int))) ≤ quadPhi m l L t := by
  have h2b := two_binom2 t
  have hkrel : (k : Int) + (t : Int) = 2 * (m : Int) + 1 := by omega
  have hcast_a : (((k * (k - 1)) : Nat) : Int) = (k : Int) * ((k : Int) - 1) := by
    have hk1 : 1 ≤ k := by omega
    rw [Int.natCast_mul, Int.natCast_sub hk1]
    simp
  have hcast_Q : ((((2 * m + 1) * (2 * m)) : Nat) : Int) =
      (((2 * m + 1 : Nat) : Int)) * (((2 * m : Nat) : Int)) := Int.natCast_mul _ _
  have hcast_m1 : (((m + 1) : Nat) : Int) = (m : Int) + 1 := by simp
  have hcast_3m1 : (((3 * m + 1) : Nat) : Int) = 3 * (m : Int) + 1 := by simp
  have hcast_2m : (((2 * m : Nat) : Int)) = 2 * (m : Int) := by simp
  have hcast_2m1 : (((2 * m + 1 : Nat) : Int)) = 2 * (m : Int) + 1 := by simp
  have hdiff : quadPhi m l L t -
      ((m + 1 : Nat) : Int) * (l * (((((2 * m + 1) * (2 * m)) : Nat) : Int) -
        (((k * (k - 1)) : Nat) : Int))) =
      ((m + 1 : Nat) : Int) * L * (2 * binom2 t) +
        l * ((t : Int) * (2 * (m : Int) * ((m : Int) - (t : Int)))) := by
    unfold quadPhi
    rw [hcast_a, hcast_Q, hcast_m1, hcast_3m1, hcast_2m, hcast_2m1]
    grind
  have hnn1 : 0 ≤ ((m + 1 : Nat) : Int) * L * (2 * binom2 t) := by
    refine Int.mul_nonneg ?_ (Int.mul_nonneg (by omega) (binom2_nonneg t))
    exact Int.mul_nonneg (Int.natCast_nonneg _) hL
  have hnn2 : 0 ≤ l * ((t : Int) * (2 * (m : Int) * ((m : Int) - (t : Int)))) := by
    apply Int.mul_nonneg hl
    apply Int.mul_nonneg _ (Int.mul_nonneg _ _)
    · simp
    · omega
    · omega
  omega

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
  intro m l L w hm hLpos hl0 hle hw
  generalize hQdef : (((2 * m + 1) * (2 * m) : Nat) : Int) = Q
  generalize hadef : (fun j : Fin (m + 1) => (((m + 1 + j.val) * (m + j.val) : Nat) : Int)) = a
  refine ⟨?_, ?_⟩
  · unfold IsValidPolicy
    refine ⟨?_, ?_⟩
    · rw [← hQdef]
      exact Int.natCast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    · intro j
      have hjlt : j.val < m + 1 := j.isLt
      have haval : a j = (((m + 1 + j.val) * (m + j.val) : Nat) : Int) := by
        rw [← hadef]
      rw [haval]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      rw [← hQdef]
      have hnat : (m + 1 + j.val) * (m + j.val) ≤ (2 * m + 1) * (2 * m) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact Int.ofNat_le.mpr hnat
  · have hpair : ∀ j : Fin (m + 1),
        ((m + 1 : Nat) : Int) * (L * a j * w ⟨m + 1 + j.val, by omega⟩ +
          l * (Q - a j) * (w ⟨m + 1 + j.val, by omega⟩ + w ⟨m - j.val, by omega⟩)) ≤
        quadPhi m l L (m + 1 + j.val) * w ⟨m + 1 + j.val, by omega⟩ +
          quadPhi m l L (m - j.val) * w ⟨m - j.val, by omega⟩ := by
      intro j
      have hjlt : j.val ≤ m := by omega
      have hU := quad_coeff_upper (m := m) (k := m + 1 + j.val) l L hl0 (by omega) (by omega)
      have hD := quad_coeff_lower (m := m) (t := m - j.val) (k := m + 1 + j.val) l L hl0
        (by omega) (by omega) (by omega)
      rw [hQdef] at hU hD
      have haval : a j = ((((m + 1 + j.val) * ((m + 1 + j.val) - 1)) : Nat) : Int) := by
        have h1 : a j = (((m + 1 + j.val) * (m + j.val) : Nat) : Int) := by rw [← hadef]
        rw [h1]
        have he : m + j.val = (m + 1 + j.val) - 1 := by omega
        rw [he]
      have hwk := hw ⟨m + 1 + j.val, by omega⟩
      have hwt := hw ⟨m - j.val, by omega⟩
      have hmulU := Int.mul_le_mul_of_nonneg_right hU hwk
      have hmulD := Int.mul_le_mul_of_nonneg_right hD hwt
      have heq : ((m + 1 : Nat) : Int) * (L * a j * w ⟨m + 1 + j.val, by omega⟩ +
            l * (Q - a j) * (w ⟨m + 1 + j.val, by omega⟩ + w ⟨m - j.val, by omega⟩)) =
          (((m + 1 : Nat) : Int) * (L * ((((m + 1 + j.val) * ((m + 1 + j.val) - 1)) : Nat) : Int) +
              l * Q - l * ((((m + 1 + j.val) * ((m + 1 + j.val) - 1)) : Nat) : Int))) *
            w ⟨m + 1 + j.val, by omega⟩ +
          (((m + 1 : Nat) : Int) * (l * (Q -
              ((((m + 1 + j.val) * ((m + 1 + j.val) - 1)) : Nat) : Int)))) *
            w ⟨m - j.val, by omega⟩ := by
        rw [haval]; grind
      omega
    have hscaled : ((m + 1 : Nat) : Int) * scaledRisk Q a l L w =
        finSum (m + 1) (fun j => ((m + 1 : Nat) : Int) * (L * a j * w ⟨m + 1 + j.val, by omega⟩ +
          l * (Q - a j) * (w ⟨m + 1 + j.val, by omega⟩ + w ⟨m - j.val, by omega⟩))) := by
      unfold scaledRisk
      rw [← finSum_const_mul]
    calc ((m + 1 : Nat) : Int) * scaledRisk Q a l L w =
          finSum (m + 1) (fun j => ((m + 1 : Nat) : Int) * (L * a j * w ⟨m + 1 + j.val, by omega⟩ +
            l * (Q - a j) * (w ⟨m + 1 + j.val, by omega⟩ + w ⟨m - j.val, by omega⟩))) := hscaled
      _ ≤ finSum (m + 1) (fun j => quadPhi m l L (m + 1 + j.val) * w ⟨m + 1 + j.val, by omega⟩ +
            quadPhi m l L (m - j.val) * w ⟨m - j.val, by omega⟩) := finSum_mono hpair
      _ = finSum (2 * m + 2) (fun t => quadPhi m l L t.val * w t) :=
          (finSum_pair_split w (quadPhi m l L)).symm
      _ = ((m + 1 : Nat) : Int) * L * (2 * momentS2 w) +
            l * (((3 * m + 1) : Nat) : Int) *
              (((2 * m : Nat) : Int) * momentS1 w - 2 * momentS2 w) := quadPhi_sum l L w

theorem pt3_moments {n a b c : Nat} {x y z : Int} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a < n + 1) (hb : b < n + 1) (hc : c < n + 1) :
    totalMass (pt3Weight (N := n + 1) a b c x y z) = x + y + z ∧
    momentS1 (pt3Weight (N := n + 1) a b c x y z) = (a : Int) * x + (b : Int) * y + (c : Int) * z ∧
    momentS2 (pt3Weight (N := n + 1) a b c x y z) = binom2 a * x + binom2 b * y + binom2 c * z := by
  refine ⟨?_, ?_, ?_⟩
  · unfold totalMass
    have hcong : finSum (n + 1) (pt3Weight (N := n + 1) a b c x y z) =
        finSum (n + 1) (fun j => (fun _ => 1) j.val * pt3Weight (N := n + 1) a b c x y z j) := by
      apply finSum_congr
      intro j
      simp
    rw [hcong, finSum_pt3 hab hac hbc ha hb hc (fun _ => 1)]
    simp
  · unfold momentS1
    exact finSum_pt3 hab hac hbc ha hb hc (fun t => (t : Int))
  · unfold momentS2
    exact finSum_pt3 hab hac hbc ha hb hc binom2

theorem witnessA_feasible (m : Nat) (hm : 1 ≤ m) :
    IsFeasibleDist (((2 * m + 1) * (2 * m + 1) : Nat) : Int)
        (((m + 1) * (2 * m + 1) * (2 * m) : Nat) : Int)
        (((m * m) * (m + 1) * (2 * m + 1) : Nat) : Int)
      (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
        (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) := by
  obtain ⟨htot, hm1, hm2⟩ := pt3_moments (n := 2 * m + 1) (a := 0) (b := m) (c := 2 * m + 1)
    (x := (1 : Int)) (y := (((2 * m * (2 * m + 1)) : Nat) : Int)) (z := (((2 * m) : Nat) : Int))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    by_cases h0 : k.val = 0
    · rw [pt3Weight_at_left k h0]; simp
    · by_cases hm' : k.val = m
      · rw [pt3Weight_at_mid k hm' (by omega)]; exact Int.natCast_nonneg _
      · by_cases hn : k.val = 2 * m + 1
        · rw [pt3Weight_at_right k hn (by omega) (by omega)]; exact Int.natCast_nonneg _
        · rw [pt3Weight_of_ne k h0 hm' hn]; omega
  · rw [htot]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
    grind
  · rw [hm1]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
    grind
  · rw [hm2]
    have h2m := two_binom2 m
    have h2n := two_binom2 (2 * m + 1)
    have hb0 : binom2 0 = 0 := by simp [binom2]
    have h2goal : 2 * (binom2 0 * 1 + binom2 m * (((2 * m * (2 * m + 1)) : Nat) : Int) +
        binom2 (2 * m + 1) * (((2 * m) : Nat) : Int)) =
        2 * (((m * m) * (m + 1) * (2 * m + 1) : Nat) : Int) := by
      rw [hb0]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
      grind
    omega

theorem witnessB_feasible (m : Nat) (hm : 1 ≤ m) :
    IsFeasibleDist (((2 * m + 1) * (2 * m + 1) : Nat) : Int)
        (((m + 1) * (2 * m + 1) * (2 * m) : Nat) : Int)
        (((m * m) * (m + 1) * (2 * m + 1) : Nat) : Int)
      (pt3Weight (N := 2 * m + 2) 0 (m + 1) (2 * m + 1)
        (((2 * m + 1) : Nat) : Int) (((2 * m + 1) * (2 * m) : Nat) : Int) 0) := by
  obtain ⟨htot, hm1, hm2⟩ := pt3_moments (n := 2 * m + 1) (a := 0) (b := m + 1) (c := 2 * m + 1)
    (x := (((2 * m + 1) : Nat) : Int)) (y := (((2 * m + 1) * (2 * m) : Nat) : Int)) (z := (0 : Int))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    by_cases h0 : k.val = 0
    · rw [pt3Weight_at_left k h0]; exact Int.natCast_nonneg _
    · by_cases hm' : k.val = m + 1
      · rw [pt3Weight_at_mid k hm' (by omega)]; exact Int.natCast_nonneg _
      · by_cases hn : k.val = 2 * m + 1
        · rw [pt3Weight_at_right k hn (by omega) (by omega)]; omega
        · rw [pt3Weight_of_ne k h0 hm' hn]; omega
  · rw [htot]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
    grind
  · rw [hm1]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
    grind
  · rw [hm2]
    have h2m := two_binom2 (m + 1)
    have hb0 : binom2 0 = 0 := by simp [binom2]
    have h2goal : 2 * (binom2 0 * (((2 * m + 1) : Nat) : Int) +
        binom2 (m + 1) * (((2 * m + 1) * (2 * m) : Nat) : Int) +
        binom2 (2 * m + 1) * 0) =
        2 * (((m * m) * (m + 1) * (2 * m + 1) : Nat) : Int) := by
      rw [hb0]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
      grind
    omega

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
  intro m hm
  generalize hDdef : (((2 * m + 1) * (2 * m + 1) : Nat) : Int) = Dd
  generalize hS1def : (((m + 1) * (2 * m + 1) * (2 * m) : Nat) : Int) = S1d
  generalize hS2def : (((m * m) * (m + 1) * (2 * m + 1) : Nat) : Int) = S2d
  generalize hldef : ((2 * m : Nat) : Int) = lv
  generalize hLdef : ((2 * m + 1 : Nat) : Int) = Lv
  generalize hQdef : (((2 * m + 1) * (2 * m) : Nat) : Int) = Qq
  generalize hadef : (fun j : Fin (m + 1) => (((m + 1 + j.val) * (m + j.val) : Nat) : Int)) = aq
  have hl_nn : 0 ≤ lv := by rw [← hldef]; exact Int.natCast_nonneg _
  have hL_pos : 0 < Lv := by rw [← hLdef]; exact Int.natCast_pos.mpr (by omega)
  have hl_le_L : lv ≤ Lv := by
    rw [← hldef, ← hLdef]
    exact Int.ofNat_le.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q a hdet
    have hQpos : 0 < Q := hdet.1
    have hi0 : 0 < m + 1 := by omega
    have him : m < m + 1 := by omega
    have ha0cases := hdet.2 ⟨0, hi0⟩
    rcases ha0cases with ha0 | ha0
    · refine ⟨pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
        (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int), ?_, ?_⟩
      · have hf := witnessA_feasible m hm
        rw [hDdef, hS1def, hS2def] at hf
        exact hf
      · have hf := witnessA_feasible m hm
        rw [hDdef, hS1def, hS2def] at hf
        have hwA_nn := hf.1
        have htermnn : ∀ j : Fin (m + 1), 0 ≤ Lv * a j *
              (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m + 1 + j.val, by omega⟩ +
            lv * (Q - a j) * ((pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m + 1 + j.val, by omega⟩ +
              (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m - j.val, by omega⟩) := by
          intro j
          have haj := hdet.2 j
          have ha_nn : 0 ≤ a j := by
            rcases haj with h | h <;> rw [h]
            · omega
            · omega
          have hQmina : 0 ≤ Q - a j := by
            rcases haj with h | h <;> rw [h]
            · omega
            · omega
          exact Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) ha_nn)
            (hwA_nn _)) (Int.mul_nonneg (Int.mul_nonneg hl_nn hQmina)
            (Int.add_nonneg (hwA_nn _) (hwA_nn _)))
        have hge := finSum_ge_two_terms (fun j => Lv * a j *
              (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m + 1 + j.val, by omega⟩ +
            lv * (Q - a j) * ((pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m + 1 + j.val, by omega⟩ +
              (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m - j.val, by omega⟩))
          hi0 him (by omega) htermnn
        have hgoaleq : scaledRisk Q a lv Lv
            (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
              (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) =
            finSum (m + 1) (fun j => Lv * a j *
              (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m + 1 + j.val, by omega⟩ +
            lv * (Q - a j) * ((pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m + 1 + j.val, by omega⟩ +
              (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m - j.val, by omega⟩)) := rfl
        rw [hgoaleq]
        have hf0 : Lv * a ⟨0, hi0⟩ *
              (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m + 1 + (⟨0, hi0⟩ : Fin (m + 1)).val, by omega⟩ +
            lv * (Q - a ⟨0, hi0⟩) * ((pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m + 1 + (⟨0, hi0⟩ : Fin (m + 1)).val, by omega⟩ +
              (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m - (⟨0, hi0⟩ : Fin (m + 1)).val, by omega⟩) =
            lv * Q * (((2 * m * (2 * m + 1)) : Nat) : Int) := by
          rw [ha0]
          have hw1 : (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int))
              ⟨m + 1 + (⟨0, hi0⟩ : Fin (m + 1)).val, by omega⟩ = 0 :=
            pt3Weight_of_ne _ (by simp) (by dsimp only; omega) (by dsimp only; omega)
          have hw2 : (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int))
              ⟨m - (⟨0, hi0⟩ : Fin (m + 1)).val, by omega⟩ =
              (((2 * m * (2 * m + 1)) : Nat) : Int) :=
            pt3Weight_at_mid _ (by simp) (by omega)
          rw [hw1, hw2]; grind
        rw [hf0] at hge
        have hamcases := hdet.2 ⟨m, him⟩
        rcases hamcases with ham | ham
        · have hfm : Lv * a ⟨m, him⟩ *
                (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                  (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m + 1 + (⟨m, him⟩ : Fin (m + 1)).val, by omega⟩ +
              lv * (Q - a ⟨m, him⟩) * ((pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                  (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m + 1 + (⟨m, him⟩ : Fin (m + 1)).val, by omega⟩ +
                (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                  (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m - (⟨m, him⟩ : Fin (m + 1)).val, by omega⟩) =
              lv * Q * ((((2 * m) : Nat) : Int) + 1) := by
            rw [ham]
            have hw1 : (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                  (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int))
                ⟨m + 1 + (⟨m, him⟩ : Fin (m + 1)).val, by omega⟩ =
                (((2 * m) : Nat) : Int) :=
              pt3Weight_at_right _ (by dsimp only; omega) (by omega) (by omega)
            have hw2 : (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                  (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int))
                ⟨m - (⟨m, him⟩ : Fin (m + 1)).val, by omega⟩ = 1 :=
              pt3Weight_at_left _ (by dsimp only; omega)
            rw [hw1, hw2]; grind
          rw [hfm] at hge
          have htarget : Q * (lv * Dd) =
              lv * Q * (((2 * m * (2 * m + 1)) : Nat) : Int) +
                lv * Q * ((((2 * m) : Nat) : Int) + 1) := by
            rw [← hldef, ← hDdef]
            simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
            grind
          omega
        · have hfm : Lv * a ⟨m, him⟩ *
                (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                  (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m + 1 + (⟨m, him⟩ : Fin (m + 1)).val, by omega⟩ +
              lv * (Q - a ⟨m, him⟩) * ((pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                  (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m + 1 + (⟨m, him⟩ : Fin (m + 1)).val, by omega⟩ +
                (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                  (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int)) ⟨m - (⟨m, him⟩ : Fin (m + 1)).val, by omega⟩) =
              Lv * Q * (((2 * m) : Nat) : Int) := by
            rw [ham]
            have hw1 : (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                  (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int))
                ⟨m + 1 + (⟨m, him⟩ : Fin (m + 1)).val, by omega⟩ =
                (((2 * m) : Nat) : Int) :=
              pt3Weight_at_right _ (by dsimp only; omega) (by omega) (by omega)
            have hw2 : (pt3Weight (N := 2 * m + 2) 0 m (2 * m + 1) 1
                  (((2 * m * (2 * m + 1)) : Nat) : Int) (((2 * m) : Nat) : Int))
                ⟨m - (⟨m, him⟩ : Fin (m + 1)).val, by omega⟩ = 1 :=
              pt3Weight_at_left _ (by dsimp only; omega)
            rw [hw1, hw2]; grind
          rw [hfm] at hge
          have htarget : Q * (lv * Dd) =
              lv * Q * (((2 * m * (2 * m + 1)) : Nat) : Int) +
                Lv * Q * (((2 * m) : Nat) : Int) := by
            rw [← hldef, ← hLdef, ← hDdef]
            simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
            grind
          omega
    · refine ⟨pt3Weight (N := 2 * m + 2) 0 (m + 1) (2 * m + 1)
        (((2 * m + 1) : Nat) : Int) (((2 * m + 1) * (2 * m) : Nat) : Int) 0, ?_, ?_⟩
      · have hf := witnessB_feasible m hm
        rw [hDdef, hS1def, hS2def] at hf
        exact hf
      · have hf := witnessB_feasible m hm
        rw [hDdef, hS1def, hS2def] at hf
        have hwB_nn := hf.1
        have htermnn : ∀ j : Fin (m + 1), 0 ≤ Lv * a j *
              (pt3Weight (N := 2 * m + 2) 0 (m + 1) (2 * m + 1)
                (((2 * m + 1) : Nat) : Int) (((2 * m + 1) * (2 * m) : Nat) : Int) 0) ⟨m + 1 + j.val, by omega⟩ +
            lv * (Q - a j) * ((pt3Weight (N := 2 * m + 2) 0 (m + 1) (2 * m + 1)
                (((2 * m + 1) : Nat) : Int) (((2 * m + 1) * (2 * m) : Nat) : Int) 0) ⟨m + 1 + j.val, by omega⟩ +
              (pt3Weight (N := 2 * m + 2) 0 (m + 1) (2 * m + 1)
                (((2 * m + 1) : Nat) : Int) (((2 * m + 1) * (2 * m) : Nat) : Int) 0) ⟨m - j.val, by omega⟩) := by
          intro j
          have haj := hdet.2 j
          have ha_nn : 0 ≤ a j := by
            rcases haj with h | h <;> rw [h]
            · omega
            · omega
          have hQmina : 0 ≤ Q - a j := by
            rcases haj with h | h <;> rw [h]
            · omega
            · omega
          exact Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) ha_nn)
            (hwB_nn _)) (Int.mul_nonneg (Int.mul_nonneg hl_nn hQmina)
            (Int.add_nonneg (hwB_nn _) (hwB_nn _)))
        have hge := finSum_ge_two_terms (fun j => Lv * a j *
              (pt3Weight (N := 2 * m + 2) 0 (m + 1) (2 * m + 1)
                (((2 * m + 1) : Nat) : Int) (((2 * m + 1) * (2 * m) : Nat) : Int) 0) ⟨m + 1 + j.val, by omega⟩ +
            lv * (Q - a j) * ((pt3Weight (N := 2 * m + 2) 0 (m + 1) (2 * m + 1)
                (((2 * m + 1) : Nat) : Int) (((2 * m + 1) * (2 * m) : Nat) : Int) 0) ⟨m + 1 + j.val, by omega⟩ +
              (pt3Weight (N := 2 * m + 2) 0 (m + 1) (2 * m + 1)
                (((2 * m + 1) : Nat) : Int) (((2 * m + 1) * (2 * m) : Nat) : Int) 0) ⟨m - j.val, by omega⟩))
          hi0 him (by omega) htermnn
        have hgoaleq : scaledRisk Q a lv Lv
            (pt3Weight (N := 2 * m + 2) 0 (m + 1) (2 * m + 1)
              (((2 * m + 1) : Nat) : Int) (((2 * m + 1) * (2 * m) : Nat) : Int) 0) =
            finSum (m + 1) (fun j => Lv * a j *
              (pt3Weight (N := 2 * m + 2) 0 (m + 1) (2 * m + 1)
                (((2 * m + 1) : Nat) : Int) (((2 * m + 1) * (2 * m) : Nat) : Int) 0) ⟨m + 1 + j.val, by omega⟩ +
            lv * (Q - a j) * ((pt3Weight (N := 2 * m + 2) 0 (m + 1) (2 * m + 1)
                (((2 * m + 1) : Nat) : Int) (((2 * m + 1) * (2 * m) : Nat) : Int) 0) ⟨m + 1 + j.val, by omega⟩ +
              (pt3Weight (N := 2 * m + 2) 0 (m + 1) (2 * m + 1)
                (((2 * m + 1) : Nat) : Int) (((2 * m + 1) * (2 * m) : Nat) : Int) 0) ⟨m - j.val, by omega⟩)) := rfl
        rw [hgoaleq]
        have hf0 : Lv * a ⟨0, hi0⟩ *
              (pt3Weight (N := 2 * m + 2) 0 (m + 1) (2 * m + 1)
                (((2 * m + 1) : Nat) : Int) (((2 * m + 1) * (2 * m) : Nat) : Int) 0) ⟨m + 1 + (⟨0, hi0⟩ : Fin (m + 1)).val, by omega⟩ +
            lv * (Q - a ⟨0, hi0⟩) * ((pt3Weight (N := 2 * m + 2) 0 (m + 1) (2 * m + 1)
                (((2 * m + 1) : Nat) : Int) (((2 * m + 1) * (2 * m) : Nat) : Int) 0) ⟨m + 1 + (⟨0, hi0⟩ : Fin (m + 1)).val, by omega⟩ +
              (pt3Weight (N := 2 * m + 2) 0 (m + 1) (2 * m + 1)
                (((2 * m + 1) : Nat) : Int) (((2 * m + 1) * (2 * m) : Nat) : Int) 0) ⟨m - (⟨0, hi0⟩ : Fin (m + 1)).val, by omega⟩) =
            Lv * Q * (((2 * m + 1) * (2 * m) : Nat) : Int) := by
          rw [ha0]
          have hw1 : (pt3Weight (N := 2 * m + 2) 0 (m + 1) (2 * m + 1)
                (((2 * m + 1) : Nat) : Int) (((2 * m + 1) * (2 * m) : Nat) : Int) 0)
              ⟨m + 1 + (⟨0, hi0⟩ : Fin (m + 1)).val, by omega⟩ =
              (((2 * m + 1) * (2 * m) : Nat) : Int) :=
            pt3Weight_at_mid _ (by simp) (by omega)
          have hw2 : (pt3Weight (N := 2 * m + 2) 0 (m + 1) (2 * m + 1)
                (((2 * m + 1) : Nat) : Int) (((2 * m + 1) * (2 * m) : Nat) : Int) 0)
              ⟨m - (⟨0, hi0⟩ : Fin (m + 1)).val, by omega⟩ = 0 :=
            pt3Weight_of_ne _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
          rw [hw1, hw2]; grind
        rw [hf0] at hge
        have hfmnn := htermnn ⟨m, him⟩
        have htarget : Q * (lv * Dd) = Lv * Q * (((2 * m + 1) * (2 * m) : Nat) : Int) := by
          rw [← hldef, ← hLdef, ← hDdef]
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
          grind
        omega
  · have h5 := odd_panel_quadratic_randomized_oversight_bound m lv Lv (fun _ => 0)
      hm hL_pos hl_nn hl_le_L (fun _ => by omega)
    rw [hQdef, hadef] at h5
    exact h5.1
  · intro w hfeas
    have hw0 := hfeas.1
    have hm1 : momentS1 w = S1d := hfeas.2.2.1
    have hm2 : momentS2 w = S2d := hfeas.2.2.2
    have h5 := odd_panel_quadratic_randomized_oversight_bound m lv Lv w
      hm hL_pos hl_nn hl_le_L hw0
    have hineq := h5.2
    rw [hQdef, hadef, hm1, hm2, hldef] at hineq
    have hId : 2 * Dd * (((m + 1 : Nat) : Int) * Lv * (2 * S2d) +
          lv * (((3 * m + 1) : Nat) : Int) * (lv * S1d - 2 * S2d)) =
        ((m + 1 : Nat) : Int) * ((8 * (m : Int) * (m : Int) + 5 * (m : Int) + 1) * Qq * (lv * Dd)) := by
      rw [← hDdef, ← hS1def, ← hS2def, ← hldef, ← hLdef, ← hQdef]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
      grind
    have hDd_nn : 0 ≤ 2 * Dd := by
      rw [← hDdef]
      exact Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
    have h1 : (2 * Dd) * (((m + 1 : Nat) : Int) * scaledRisk Qq aq lv Lv w) ≤
        (2 * Dd) * (((m + 1 : Nat) : Int) * Lv * (2 * S2d) +
          lv * (((3 * m + 1) : Nat) : Int) * (lv * S1d - 2 * S2d)) :=
      Int.mul_le_mul_of_nonneg_left hineq hDd_nn
    have h2 : (2 * Dd) * (((m + 1 : Nat) : Int) * Lv * (2 * S2d) +
          lv * (((3 * m + 1) : Nat) : Int) * (lv * S1d - 2 * S2d)) =
        ((m + 1 : Nat) : Int) * ((8 * (m : Int) * (m : Int) + 5 * (m : Int) + 1) * Qq * (lv * Dd)) := hId
    have h3 : ((m + 1 : Nat) : Int) * (2 * Dd * scaledRisk Qq aq lv Lv w) =
        (2 * Dd) * (((m + 1 : Nat) : Int) * scaledRisk Qq aq lv Lv w) := by grind
    have hcancel : ((m + 1 : Nat) : Int) * (2 * Dd * scaledRisk Qq aq lv Lv w) ≤
        ((m + 1 : Nat) : Int) * ((8 * (m : Int) * (m : Int) + 5 * (m : Int) + 1) * Qq * (lv * Dd)) := by
      omega
    exact Int.le_of_mul_le_mul_left hcancel (Int.natCast_pos.mpr (by omega))
  · rw [← hDdef]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
    have hmnn : 0 ≤ (m : Int) := Int.natCast_nonneg _
    have hId : 2 * ((((2 : Nat) : Int) * (m : Int) + 1) * (((2 : Nat) : Int) * (m : Int) + 1)) =
        (8 * (m : Int) * (m : Int) + 5 * (m : Int) + 1) + (3 * (m : Int) + 1) := by grind
    omega

theorem finSum_two (f : Fin 2 → Int) : finSum 2 f = f 0 + f 1 := by
  simp [finSum]

theorem finSum_four (f : Fin 4 → Int) : finSum 4 f = f 0 + f 1 + f 2 + f 3 := by
  simp [finSum]

theorem totalMass_four (w : Fin 4 → Int) :
    totalMass w = w 0 + w 1 + w 2 + w 3 := by
  simp [totalMass, finSum_four]

theorem momentS1_four (w : Fin 4 → Int) :
    momentS1 w = w 1 + 2 * w 2 + 3 * w 3 := by
  have h2 : (((2 : Nat) : Int)) = 2 := by decide
  have h3 : (((3 : Nat) : Int)) = 3 := by decide
  have hv3 : (3 : Fin 4).val = 3 := by decide
  simp [momentS1, finSum_four, h2, h3, hv3]

theorem momentS2_four (w : Fin 4 → Int) :
    momentS2 w = w 2 + 3 * w 3 := by
  have hb0 : binom2 0 = 0 := by decide
  have hb1 : binom2 1 = 0 := by decide
  have hb2 : binom2 2 = 1 := by decide
  have hb3 : binom2 3 = 3 := by decide
  have hv3 : (3 : Fin 4).val = 3 := by decide
  simp [momentS2, finSum_four, hb0, hb1, hb2, hb3, hv3]

theorem scaledRisk_four (Q : Int) (a : Fin 2 → Int) (l L : Int) (w : Fin 4 → Int) :
    scaledRisk Q a l L w =
      L * a 0 * w 2 + l * (Q - a 0) * (w 2 + w 1) +
        (L * a 1 * w 3 + l * (Q - a 1) * (w 3 + w 0)) := by
  simp [scaledRisk, finSum_two]

theorem w4_sums {D S1 S2 : Int} {w : Fin 4 → Int} (hfeas : IsFeasibleDist D S1 S2 w) :
    (w 1 + w 2 = S1 - S2) ∧ (w 0 + w 3 = D - S1 + S2) ∧ (w 2 + 3 * w 3 = S2) ∧
    (w 0 + w 1 + w 2 + w 3 = D) ∧ (w 1 + 2 * w 2 + 3 * w 3 = S1) := by
  obtain ⟨hw, hD, hS1, hS2⟩ := hfeas
  rw [totalMass_four] at hD
  rw [momentS1_four] at hS1
  rw [momentS2_four] at hS2
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

def w4Of (D S1 S2 K T : Int) : Fin 4 → Int :=
  fun j => if j.val = 0 then K * (D - S1 + S2) - T
    else if j.val = 1 then K * (S1 - S2) - (K * S2 - 3 * T)
    else if j.val = 2 then K * S2 - 3 * T
    else if j.val = 3 then T else 0

theorem w4Of_zero (D S1 S2 K T : Int) :
    w4Of D S1 S2 K T 0 = K * (D - S1 + S2) - T := by simp [w4Of]

theorem w4Of_one (D S1 S2 K T : Int) :
    w4Of D S1 S2 K T 1 = K * (S1 - S2) - (K * S2 - 3 * T) := by simp [w4Of]

theorem w4Of_two (D S1 S2 K T : Int) :
    w4Of D S1 S2 K T 2 = K * S2 - 3 * T := by simp [w4Of]

theorem w4Of_three (D S1 S2 K T : Int) :
    w4Of D S1 S2 K T 3 = T := by
  have h : (3 : Fin 4).val = 3 := by decide
  simp [w4Of, h]

theorem w4Of_feasible {D S1 S2 K T : Int}
    (hT0 : 0 ≤ T) (hT1 : 3 * T ≤ K * S2) (hT2 : T ≤ K * (D - S1 + S2))
    (hT3 : K * (2 * S2 - S1) ≤ 3 * T) :
    IsFeasibleDist (K * D) (K * S1) (K * S2) (w4Of D S1 S2 K T) ∧
    w4Of D S1 S2 K T 0 = K * (D - S1 + S2) - T ∧
    w4Of D S1 S2 K T 1 = K * (S1 - S2) - (K * S2 - 3 * T) ∧
    w4Of D S1 S2 K T 2 = K * S2 - 3 * T ∧
    w4Of D S1 S2 K T 3 = T := by
  refine ⟨?_, w4Of_zero D S1 S2 K T, w4Of_one D S1 S2 K T, w4Of_two D S1 S2 K T,
    w4Of_three D S1 S2 K T⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    by_cases h0 : j.val = 0
    · have hv : w4Of D S1 S2 K T j = K * (D - S1 + S2) - T := by simp [w4Of, h0]
      rw [hv]; omega
    · by_cases h1 : j.val = 1
      · have hv : w4Of D S1 S2 K T j = K * (S1 - S2) - (K * S2 - 3 * T) := by
          simp [w4Of, h0, h1]
        rw [hv]
        have heq : K * (S1 - S2) - (K * S2 - 3 * T) = 3 * T - K * (2 * S2 - S1) := by grind
        rw [heq]; omega
      · by_cases h2 : j.val = 2
        · have hv : w4Of D S1 S2 K T j = K * S2 - 3 * T := by simp [w4Of, h0, h1, h2]
          rw [hv]; omega
        · by_cases h3 : j.val = 3
          · have hv : w4Of D S1 S2 K T j = T := by simp [w4Of, h0, h1, h2, h3]
            rw [hv]; omega
          · have hjlt : j.val < 4 := j.isLt
            omega
  · rw [totalMass_four, w4Of_zero, w4Of_one, w4Of_two, w4Of_three]; grind
  · rw [momentS1_four, w4Of_one, w4Of_two, w4Of_three]; grind
  · rw [momentS2_four, w4Of_two, w4Of_three]; grind

theorem lo_mul_le_or {D S1 S2 l L : Int} (hfeas : Feasible3 D S1 S2) (hle : l ≤ L) :
    L * max 0 (2 * S2 - S1) ≤ L * S2 - l * (S1 - S2) ∨ L * max 0 (2 * S2 - S1) = 0 := by
  obtain ⟨hD, hS2nn, hS2le, hsle, h2le⟩ := hfeas
  by_cases h : 2 * S2 - S1 ≤ 0
  · right
    have hmax : max 0 (2 * S2 - S1) = 0 := by omega
    rw [hmax]; simp
  · left
    have hmax : max 0 (2 * S2 - S1) = 2 * S2 - S1 := by omega
    rw [hmax]
    have hdiff : (L * S2 - l * (S1 - S2)) - L * (2 * S2 - S1) = (L - l) * (S1 - S2) := by grind
    have hnn : 0 ≤ (L - l) * (S1 - S2) := Int.mul_nonneg (by omega) (by omega)
    omega

theorem three_judge_price_of_determinism_exact :
    (∀ (D S1 S2 l L : Int), Feasible3 D S1 S2 → 0 < L → 0 ≤ l → l ≤ L →
      7 * V3Det D S1 S2 l L ≤ 9 * V3Minimax D S1 S2 l L) ∧
    (∃ (D S1 S2 l L : Int), Feasible3 D S1 S2 ∧ 0 < L ∧ 0 ≤ l ∧ l ≤ L ∧
      0 < V3Minimax D S1 S2 l L ∧
      7 * V3Det D S1 S2 l L = 9 * V3Minimax D S1 S2 l L) := by
  refine ⟨?_, ?_⟩
  · intro D S1 S2 l L hfeas hLpos hl0 hle
    obtain ⟨hD, hS2nn, hS2le, hsle, h2le⟩ := hfeas
    have hsnn : 0 ≤ S1 - S2 := by omega
    have hAnn : 0 ≤ D - S1 + S2 := by omega
    have hLnn : 0 ≤ L := by omega
    have hUle : val3Unam D S1 S2 l L ≤ L * S2 + 3 * (l * (S1 - S2)) := by
      unfold val3Unam
      have hmul : L * min S2 (3 * (D - S1 + S2)) ≤ L * S2 := by
        apply Int.mul_le_mul_of_nonneg_left _ hLnn
        omega
      have heq : 3 * l * (S1 - S2) = 3 * (l * (S1 - S2)) := by grind
      omega
    have hMle : val3Maj S1 S2 L ≤ 3 * (L * S2) := by
      unfold val3Maj
      have hfact : 3 * S2 - 2 * max 0 (2 * S2 - S1) ≤ 3 * S2 := by
        have h1 : 0 ≤ max 0 (2 * S2 - S1) := by omega
        omega
      have hmul := Int.mul_le_mul_of_nonneg_left hfact hLnn
      have heq : L * (3 * S2) = 3 * (L * S2) := by grind
      omega
    have hRandEq : val3Rand S1 S2 l L = L * S2 + 2 * (l * (S1 - S2)) := by
      unfold val3Rand; grind
    have hVnn : 0 ≤ V3Det D S1 S2 l L := by
      have hesc : 0 ≤ val3Esc D l := by
        unfold val3Esc
        exact Int.mul_nonneg (Int.mul_nonneg (by omega) hl0) (by omega)
      have hunam : 0 ≤ val3Unam D S1 S2 l L := by
        unfold val3Unam
        apply Int.add_nonneg
        · apply Int.mul_nonneg hLnn
          omega
        · exact Int.mul_nonneg (Int.mul_nonneg (by omega) hl0) hsnn
      have hmaj : 0 ≤ val3Maj S1 S2 L := by
        unfold val3Maj
        apply Int.mul_nonneg hLnn
        have hlo : max 0 (2 * S2 - S1) ≤ 2 * S2 := by omega
        omega
      unfold V3Det
      omega
    have hU : V3Det D S1 S2 l L ≤ val3Unam D S1 S2 l L := by
      unfold V3Det; omega
    have hM : V3Det D S1 S2 l L ≤ val3Maj S1 S2 L := by
      unfold V3Det; omega
    have h7rand : 7 * V3Det D S1 S2 l L ≤ 9 * val3Rand S1 S2 l L := by
      rw [hRandEq]
      omega
    by_cases hle2 : V3Det D S1 S2 l L ≤ val3Rand S1 S2 l L
    · have hveq : V3Minimax D S1 S2 l L = V3Det D S1 S2 l L := by
        unfold V3Minimax; omega
      rw [hveq]; omega
    · have hveq : V3Minimax D S1 S2 l L = val3Rand S1 S2 l L := by
        unfold V3Minimax; omega
      rw [hveq]; exact h7rand
  · refine ⟨18, 21, 9, 1, 2, by unfold Feasible3; decide, by decide, by decide, by decide, by decide, by decide⟩

theorem three_judge_minimax_saddle_point :
    ∀ (D S1 S2 l L : Int), Feasible3 D S1 S2 → 0 < L → 0 ≤ l → l ≤ L →
      (∃ (Q : Int) (a : Fin 2 → Int), IsValidPolicy Q a ∧
        ∀ (K : Int), 0 < K → ∀ w : Fin 4 → Int,
          IsFeasibleDist (K * D) (K * S1) (K * S2) w →
            3 * scaledRisk Q a l L w ≤ Q * (K * V3Minimax D S1 S2 l L)) ∧
      (∃ w : Fin 4 → Int, IsFeasibleDist (3 * L * D) (3 * L * S1) (3 * L * S2) w ∧
        ∀ (Q : Int) (a : Fin 2 → Int), IsValidPolicy Q a →
          Q * (3 * L * V3Minimax D S1 S2 l L) ≤ 3 * scaledRisk Q a l L w) := by
  intro D S1 S2 l L hfeas hLpos hl0 hle
  have hfeas_copy := hfeas
  obtain ⟨hDpos, hS2nn, hS2le, hsle, h2le⟩ := hfeas
  generalize hsdef : (S1 - S2) = s
  generalize hAdef : (D - S1 + S2) = A
  generalize hlodef : max 0 (2 * S2 - S1) = lo
  generalize hhidef : min S2 (3 * A) = hi
  generalize hM0def : (L * S2 - l * s) = M0
  generalize hM1def : (3 * l * A) = M1
  generalize hEdef : min (L * hi) (max (L * lo) (min M0 M1)) = E
  have hsnn : 0 ≤ s := by rw [← hsdef]; omega
  have hAnn : 0 ≤ A := by rw [← hAdef]; omega
  have hLnn : 0 ≤ L := by omega
  have hsA : D = s + A := by rw [← hsdef, ← hAdef]; grind
  have hlohi : lo ≤ hi := by rw [← hlodef, ← hhidef]; omega
  have hlonn : 0 ≤ lo := by rw [← hlodef]; omega
  have hhiS2 : hi ≤ S2 := by rw [← hhidef]; omega
  have hhi3A : hi ≤ 3 * A := by rw [← hhidef]; omega
  have hLlohi : L * lo ≤ L * hi := Int.mul_le_mul_of_nonneg_left hlohi hLnn
  have hElo : L * lo ≤ E := by rw [← hEdef]; omega
  have hEhi : E ≤ L * hi := by rw [← hEdef]; omega
  have hMle_hi : min M0 M1 ≤ L * hi := by
    have hM0le : M0 ≤ L * S2 := by
      rw [← hM0def]
      have hnn : 0 ≤ l * s := Int.mul_nonneg hl0 hsnn
      omega
    have hM1le : M1 ≤ 3 * (L * A) := by
      rw [← hM1def]
      have hmul : (3 * l) * A ≤ (3 * L) * A :=
        Int.mul_le_mul_of_nonneg_right (by omega) hAnn
      have heq : (3 * L) * A = 3 * (L * A) := by grind
      omega
    have hle1 : min M0 M1 ≤ L * S2 := by omega
    have hle2 : min M0 M1 ≤ 3 * (L * A) := by omega
    rw [← hhidef]
    by_cases hcase : S2 ≤ 3 * A
    · have hmin : min S2 (3 * A) = S2 := by omega
      rw [hmin]; exact hle1
    · have hmin : min S2 (3 * A) = 3 * A := by omega
      rw [hmin]
      have heq : L * (3 * A) = 3 * (L * A) := by grind
      omega
  have hEgeM : min M0 M1 ≤ E := by rw [← hEdef]; omega
  have hEcases : E = L * lo ∨ E = min M0 M1 := by rw [← hEdef]; omega
  have hLlo_nn : 0 ≤ L * lo := Int.mul_nonneg hLnn hlonn
  have hilo_or : L * lo ≤ M0 ∨ L * lo = 0 := by
    have h := lo_mul_le_or hfeas_copy hle
    rw [hlodef, hsdef, hM0def] at h
    exact h
  refine ⟨?_, ?_⟩
  · have hVcases : V3Minimax D S1 S2 l L = val3Esc D l ∨
        V3Minimax D S1 S2 l L = val3Unam D S1 S2 l L ∨
        V3Minimax D S1 S2 l L = val3Maj S1 S2 L ∨
        V3Minimax D S1 S2 l L = val3Rand S1 S2 l L := by
      unfold V3Minimax V3Det; omega
    rcases hVcases with hVc | hVc | hVc | hVc
    · refine ⟨1, fun _ => 0, ⟨by decide, fun j => ⟨by simp, by simp⟩⟩, ?_⟩
      intro K hKpos w hwfeas
      obtain ⟨h12, h03, h23, h0123, h123⟩ := w4_sums hwfeas
      have hrisk : scaledRisk 1 (fun _ : Fin 2 => (0 : Int)) l L w = l * (K * D) := by
        rw [scaledRisk_four]
        grind
      rw [hrisk, hVc]
      have heq : (3 : Int) * (l * (K * D)) = 1 * (K * val3Esc D l) := by
        unfold val3Esc; grind
      omega
    · refine ⟨1, fun j => (j.val : Int), ⟨by decide, fun j => ⟨by simp, by
        show (((j.val : Nat) : Int)) ≤ 1
        have hj2 : j.val < 2 := j.isLt
        omega⟩⟩, ?_⟩
      intro K hKpos w hwfeas
      obtain ⟨h12, h03, h23, h0123, h123⟩ := w4_sums hwfeas
      have h12s : w 1 + w 2 = K * s := by
        have heq : K * S1 - K * S2 = K * s := by rw [← hsdef]; grind
        omega
      have h03s : w 0 + w 3 = K * A := by
        have heq : K * D - K * S1 + K * S2 = K * A := by rw [← hAdef]; grind
        omega
      have hw0nn : 0 ≤ w 0 := hwfeas.1 0
      have hw1nn : 0 ≤ w 1 := hwfeas.1 1
      have hw2nn : 0 ≤ w 2 := hwfeas.1 2
      have hw3nn : 0 ≤ w 3 := hwfeas.1 3
      have hrisk : scaledRisk 1 (fun j : Fin 2 => (j.val : Int)) l L w =
          L * w 3 + l * (K * s) := by
        rw [scaledRisk_four]
        simp only [Fin.val_zero, Fin.val_one]
        grind
      rw [hrisk, hVc]
      have h3w3 : 3 * w 3 ≤ K * hi := by
        by_cases hcase : S2 ≤ 3 * A
        · have hhi_eq : hi = S2 := by rw [← hhidef]; omega
          rw [hhi_eq]; omega
        · have hhi_eq : hi = 3 * A := by rw [← hhidef]; omega
          rw [hhi_eq]
          have heq : K * (3 * A) = 3 * (K * A) := by grind
          omega
      have hmul : L * (3 * w 3) ≤ L * (K * hi) :=
        Int.mul_le_mul_of_nonneg_left h3w3 hLnn
      have hunam_eq : 1 * (K * val3Unam D S1 S2 l L) =
          L * (K * hi) + 3 * (l * (K * s)) := by
        unfold val3Unam
        rw [hAdef, hsdef, ← hhidef]; grind
      rw [hunam_eq]
      have heq : (3 : Int) * (L * w 3) = L * (3 * w 3) := by grind
      omega
    · refine ⟨1, fun _ => 1, ⟨by decide, fun j => ⟨by simp, by simp⟩⟩, ?_⟩
      intro K hKpos w hwfeas
      obtain ⟨h12, h03, h23, h0123, h123⟩ := w4_sums hwfeas
      have hw1nn : 0 ≤ w 1 := hwfeas.1 1
      have hw3nn : 0 ≤ w 3 := hwfeas.1 3
      have hrisk : scaledRisk 1 (fun _ : Fin 2 => (1 : Int)) l L w = L * (w 2 + w 3) := by
        rw [scaledRisk_four]
        grind
      rw [hrisk, hVc]
      have hlo3 : K * lo ≤ 3 * w 3 := by
        have hident : 2 * (K * S2) - K * S1 ≤ 3 * w 3 := by omega
        have heqarg : K * (2 * S2 - S1) = 2 * (K * S2) - K * S1 := by grind
        by_cases hcase : 2 * S2 - S1 ≤ 0
        · have hlo_eq : lo = 0 := by rw [← hlodef]; omega
          rw [hlo_eq]; omega
        · have hlo_eq : lo = 2 * S2 - S1 := by rw [← hlodef]; omega
          rw [hlo_eq]; omega
      have h3t : 3 * (w 2 + w 3) ≤ 3 * (K * S2) - 2 * (K * lo) := by omega
      have hmul : L * (3 * (w 2 + w 3)) ≤ L * (3 * (K * S2) - 2 * (K * lo)) :=
        Int.mul_le_mul_of_nonneg_left h3t hLnn
      have hmaj_eq : 1 * (K * val3Maj S1 S2 L) =
          L * (3 * (K * S2) - 2 * (K * lo)) := by
        unfold val3Maj
        rw [hlodef]; grind
      rw [hmaj_eq]
      have heq : (3 : Int) * (L * (w 2 + w 3)) = L * (3 * (w 2 + w 3)) := by grind
      omega
    · refine ⟨3, fun j => if j.val = 0 then 1 else 3, ⟨by decide, ?_⟩, ?_⟩
      · intro j
        have hj2 : j.val < 2 := j.isLt
        by_cases hj : j.val = 0 <;> simp [hj]
      · intro K hKpos w hwfeas
        obtain ⟨h12, h03, h23, h0123, h123⟩ := w4_sums hwfeas
        have h12s : w 1 + w 2 = K * s := by
          have heq : K * S1 - K * S2 = K * s := by rw [← hsdef]; grind
          omega
        have hrisk : scaledRisk 3 (fun j : Fin 2 => if j.val = 0 then 1 else 3) l L w =
            L * (K * S2) + 2 * (l * (K * s)) := by
          rw [scaledRisk_four]
          simp only [Fin.val_zero, Fin.val_one]
          grind
        have hrand_eq : 3 * (K * val3Rand S1 S2 l L) =
            3 * (L * (K * S2) + 2 * (l * (K * s))) := by
          unfold val3Rand
          rw [hsdef]; grind
        rw [hrisk, hVc, hrand_eq]
        omega
  · have hEonn : 0 ≤ E := by omega
    have hEleLS2 : E ≤ L * S2 := by
      have hmul : L * hi ≤ L * S2 := Int.mul_le_mul_of_nonneg_left hhiS2 hLnn
      omega
    have hEle3LA : E ≤ L * (3 * A) := by
      have hmul : L * hi ≤ L * (3 * A) := Int.mul_le_mul_of_nonneg_left hhi3A hLnn
      omega
    have hT1 : 3 * E ≤ (3 * L) * S2 := by
      have hmul : 3 * E ≤ 3 * (L * S2) :=
        Int.mul_le_mul_of_nonneg_left hEleLS2 (by omega)
      have heq : (3 * L) * S2 = 3 * (L * S2) := by grind
      omega
    have hT2 : E ≤ (3 * L) * A := by
      have heq : (3 * L) * A = L * (3 * A) := by grind
      omega
    have hT3 : (3 * L) * (2 * S2 - S1) ≤ 3 * E := by
      have harg : 2 * S2 - S1 ≤ lo := by rw [← hlodef]; omega
      have hmul1 : L * (2 * S2 - S1) ≤ L * lo := Int.mul_le_mul_of_nonneg_left harg hLnn
      have hmul2 : 3 * (L * lo) ≤ 3 * E := Int.mul_le_mul_of_nonneg_left hElo (by omega)
      have heq : (3 * L) * (2 * S2 - S1) = 3 * (L * (2 * S2 - S1)) := by grind
      omega
    have hT2' : E ≤ (3 * L) * (D - S1 + S2) := by rw [hAdef]; exact hT2
    obtain ⟨hwfeas, hw0v, hw1v, hw2v, hw3v⟩ :=
      w4Of_feasible (D := D) (S1 := S1) (S2 := S2) (K := 3 * L) (T := E) hEonn hT1 hT2' hT3
    refine ⟨w4Of D S1 S2 (3 * L) E, hwfeas, ?_⟩
    intro Q a hvalid
    have hQpos : 0 < Q := hvalid.1
    have hQnn : 0 ≤ Q := by omega
    have ha0nn : 0 ≤ a 0 := (hvalid.2 0).1
    have ha0le : a 0 ≤ Q := (hvalid.2 0).2
    have ha1nn : 0 ≤ a 1 := (hvalid.2 1).1
    have ha1le : a 1 ≤ Q := (hvalid.2 1).2
    have hVesc : V3Minimax D S1 S2 l L ≤ 3 * l * D := by
      have h : V3Minimax D S1 S2 l L ≤ val3Esc D l := by
        unfold V3Minimax V3Det; omega
      unfold val3Esc at h; exact h
    have hVunam : V3Minimax D S1 S2 l L ≤ L * hi + 3 * (l * s) := by
      have h : V3Minimax D S1 S2 l L ≤ val3Unam D S1 S2 l L := by
        unfold V3Minimax V3Det; omega
      have heq : val3Unam D S1 S2 l L = L * hi + 3 * (l * s) := by
        unfold val3Unam
        rw [hAdef, hsdef, ← hhidef]; grind
      omega
    have hVmaj : V3Minimax D S1 S2 l L ≤ L * (3 * S2 - 2 * lo) := by
      have h : V3Minimax D S1 S2 l L ≤ val3Maj S1 S2 L := by
        unfold V3Minimax V3Det; omega
      have heq : val3Maj S1 S2 L = L * (3 * S2 - 2 * lo) := by
        unfold val3Maj
        rw [hlodef]
      omega
    have hVrand : V3Minimax D S1 S2 l L ≤ L * S2 + 2 * (l * s) := by
      have h : V3Minimax D S1 S2 l L ≤ val3Rand S1 S2 l L := by
        unfold V3Minimax; omega
      have heq : val3Rand S1 S2 l L = L * S2 + 2 * (l * s) := by
        unfold val3Rand
        rw [hsdef]; grind
      omega
    have hc01 : Q * V3Minimax D S1 S2 l L ≤ Q * (3 * (l * s) + E) := by
      by_cases hCy : 0 ≤ E - M1
      · have hge : 3 * l * D ≤ 3 * (l * s) + E := by
          have heq : 3 * l * D = 3 * (l * s) + M1 := by
            rw [← hM1def, ← hsdef, ← hAdef]; grind
          omega
        have h1 : Q * V3Minimax D S1 S2 l L ≤ Q * (3 * l * D) :=
          Int.mul_le_mul_of_nonneg_left hVesc hQnn
        have h2 : Q * (3 * l * D) ≤ Q * (3 * (l * s) + E) :=
          Int.mul_le_mul_of_nonneg_left hge hQnn
        omega
      · have hEgeM0 : M0 ≤ E := by
          by_cases hM : M0 ≤ M1
          · have hmin : min M0 M1 = M0 := by omega
            omega
          · have hmin : min M0 M1 = M1 := by omega
            omega
        have hge : L * S2 + 2 * (l * s) ≤ 3 * (l * s) + E := by
          have heq : L * S2 + 2 * (l * s) = 3 * (l * s) + M0 := by
            rw [← hM0def, ← hsdef]; grind
          omega
        have h1 : Q * V3Minimax D S1 S2 l L ≤ Q * (L * S2 + 2 * (l * s)) :=
          Int.mul_le_mul_of_nonneg_left hVrand hQnn
        have h2 : Q * (L * S2 + 2 * (l * s)) ≤ Q * (3 * (l * s) + E) :=
          Int.mul_le_mul_of_nonneg_left hge hQnn
        omega
    have hc10 : Q * V3Minimax D S1 S2 l L ≤ Q * (3 * l * D + 3 * (M0 - E)) := by
      by_cases hcase : E ≤ M0
      · have hge : 3 * l * D ≤ 3 * l * D + 3 * (M0 - E) := by omega
        have h1 : Q * V3Minimax D S1 S2 l L ≤ Q * (3 * l * D) :=
          Int.mul_le_mul_of_nonneg_left hVesc hQnn
        have h2 : Q * (3 * l * D) ≤ Q * (3 * l * D + 3 * (M0 - E)) :=
          Int.mul_le_mul_of_nonneg_left hge hQnn
        omega
      · have hEeq : E = L * lo := by
          rcases hEcases with h | h
          · exact h
          · omega
        have hLlo0 : L * lo = 0 := by
          rcases hilo_or with h | h
          · omega
          · exact h
        have hge : L * (3 * S2 - 2 * lo) ≤ 3 * l * D + 3 * (M0 - E) := by
          have heq1 : 3 * l * D + 3 * (M0 - E) = 3 * (l * A) + 3 * (L * S2) := by
            rw [← hM0def, ← hsdef, ← hAdef, hEeq, hLlo0]; grind
          have heq2 : L * (3 * S2 - 2 * lo) = 3 * (L * S2) - 2 * (L * lo) := by grind
          have hnn : 0 ≤ 3 * (l * A) :=
            Int.mul_nonneg (by omega) (Int.mul_nonneg hl0 hAnn)
          omega
        have h1 : Q * V3Minimax D S1 S2 l L ≤ Q * (L * (3 * S2 - 2 * lo)) :=
          Int.mul_le_mul_of_nonneg_left hVmaj hQnn
        have h2 : Q * (L * (3 * S2 - 2 * lo)) ≤ Q * (3 * l * D + 3 * (M0 - E)) :=
          Int.mul_le_mul_of_nonneg_left hge hQnn
        omega
    have hc11 : Q * V3Minimax D S1 S2 l L ≤
        Q * (3 * l * D + 3 * (M0 - E) + (E - M1)) := by
      by_cases hcase : E ≤ M0
      · have hge : L * S2 + 2 * (l * s) ≤ 3 * l * D + 3 * (M0 - E) + (E - M1) := by
          have heq1 : 3 * l * D + 3 * (M0 - E) + (E - M1) = 3 * (l * s) + 3 * M0 - 2 * E := by
            rw [← hM0def, ← hM1def, ← hsdef, ← hAdef]; grind
          have heq2 : L * S2 + 2 * (l * s) = 3 * (l * s) + M0 := by
            rw [← hM0def, ← hsdef]; grind
          omega
        have h1 : Q * V3Minimax D S1 S2 l L ≤ Q * (L * S2 + 2 * (l * s)) :=
          Int.mul_le_mul_of_nonneg_left hVrand hQnn
        have h2 : Q * (L * S2 + 2 * (l * s)) ≤ Q * (3 * l * D + 3 * (M0 - E) + (E - M1)) :=
          Int.mul_le_mul_of_nonneg_left hge hQnn
        omega
      · have hEeq : E = L * lo := by
          rcases hEcases with h | h
          · exact h
          · omega
        have hge : L * (3 * S2 - 2 * lo) = 3 * l * D + 3 * (M0 - E) + (E - M1) := by
          rw [← hM0def, ← hM1def, ← hsdef, ← hAdef, hEeq]; grind
        have h1 : Q * V3Minimax D S1 S2 l L ≤ Q * (L * (3 * S2 - 2 * lo)) :=
          Int.mul_le_mul_of_nonneg_left hVmaj hQnn
        have h2 : Q * (L * (3 * S2 - 2 * lo)) =
            Q * (3 * l * D + 3 * (M0 - E) + (E - M1)) := by rw [hge]
        omega
    have hc00 : Q * V3Minimax D S1 S2 l L ≤ Q * (3 * l * D) :=
      Int.mul_le_mul_of_nonneg_left hVesc hQnn
    have hmain : Q * V3Minimax D S1 S2 l L ≤
        Q * (3 * l * D) + a 0 * (3 * (M0 - E)) + a 1 * (E - M1) := by
      by_cases hCx : 0 ≤ 3 * (M0 - E)
      · by_cases hCy : 0 ≤ E - M1
        · have h1 : 0 ≤ a 0 * (3 * (M0 - E)) := Int.mul_nonneg ha0nn hCx
          have h2 : 0 ≤ a 1 * (E - M1) := Int.mul_nonneg ha1nn hCy
          omega
        · have hCy' : E - M1 ≤ 0 := by omega
          have hnn : 0 ≤ (Q - a 1) * (-(E - M1)) :=
            Int.mul_nonneg (by omega) (by omega)
          have heq : (Q - a 1) * (-(E - M1)) = a 1 * (E - M1) - Q * (E - M1) := by grind
          have h1 : 0 ≤ a 0 * (3 * (M0 - E)) := Int.mul_nonneg ha0nn hCx
          have hc01' : Q * V3Minimax D S1 S2 l L ≤ Q * (3 * l * D) + Q * (E - M1) := by
            have heq2 : Q * (3 * l * D) + Q * (E - M1) = Q * (3 * (l * s) + E) := by
              rw [← hM1def, ← hsdef, ← hAdef]; grind
            omega
          omega
      · by_cases hCy : 0 ≤ E - M1
        · have hCx' : 3 * (M0 - E) ≤ 0 := by omega
          have hnn : 0 ≤ (Q - a 0) * (-(3 * (M0 - E))) :=
            Int.mul_nonneg (by omega) (by omega)
          have heq : (Q - a 0) * (-(3 * (M0 - E))) =
              a 0 * (3 * (M0 - E)) - Q * (3 * (M0 - E)) := by grind
          have h2 : 0 ≤ a 1 * (E - M1) := Int.mul_nonneg ha1nn hCy
          have hc10' : Q * V3Minimax D S1 S2 l L ≤
              Q * (3 * l * D) + Q * (3 * (M0 - E)) := by
            have heq2 : Q * (3 * l * D) + Q * (3 * (M0 - E)) =
                Q * (3 * l * D + 3 * (M0 - E)) := by grind
            omega
          omega
        · have hCx' : 3 * (M0 - E) ≤ 0 := by omega
          have hCy' : E - M1 ≤ 0 := by omega
          have hnn0 : 0 ≤ (Q - a 0) * (-(3 * (M0 - E))) :=
            Int.mul_nonneg (by omega) (by omega)
          have heq0 : (Q - a 0) * (-(3 * (M0 - E))) =
              a 0 * (3 * (M0 - E)) - Q * (3 * (M0 - E)) := by grind
          have hnn1 : 0 ≤ (Q - a 1) * (-(E - M1)) :=
            Int.mul_nonneg (by omega) (by omega)
          have heq1 : (Q - a 1) * (-(E - M1)) = a 1 * (E - M1) - Q * (E - M1) := by grind
          have hc11' : Q * V3Minimax D S1 S2 l L ≤
              Q * (3 * l * D) + Q * (3 * (M0 - E)) + Q * (E - M1) := by
            have heq2 : Q * (3 * l * D) + Q * (3 * (M0 - E)) + Q * (E - M1) =
                Q * (3 * l * D + 3 * (M0 - E) + (E - M1)) := by grind
            omega
          omega
    have hkey : 3 * scaledRisk Q a l L (w4Of D S1 S2 (3 * L) E) =
        (3 * L) * (Q * (3 * l * D) + a 0 * (3 * (M0 - E)) + a 1 * (E - M1)) := by
      rw [scaledRisk_four, hw0v, hw1v, hw2v, hw3v, hAdef, hsdef, ← hM0def, ← hM1def]
      grind
    rw [hkey]
    have hmul : (3 * L) * (Q * V3Minimax D S1 S2 l L) ≤
        (3 * L) * (Q * (3 * l * D) + a 0 * (3 * (M0 - E)) + a 1 * (E - M1)) :=
      Int.mul_le_mul_of_nonneg_left hmain (by omega)
    have heq : (3 * L) * (Q * V3Minimax D S1 S2 l L) = Q * (3 * L * V3Minimax D S1 S2 l L) := by
      grind
    omega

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
  intro D S1 S2 l L hfeas hLpos hl0 hle
  have hfeas_copy := hfeas
  obtain ⟨hDpos, hS2nn, hS2le, hsle, h2le⟩ := hfeas
  generalize hsdef : (S1 - S2) = s
  generalize hAdef : (D - S1 + S2) = A
  generalize hlodef : max 0 (2 * S2 - S1) = lo
  generalize hhidef : min S2 (3 * A) = hi
  have hsnn : 0 ≤ s := by rw [← hsdef]; omega
  have hAnn : 0 ≤ A := by rw [← hAdef]; omega
  have hLnn : 0 ≤ L := by omega
  have hsA : D = s + A := by rw [← hsdef, ← hAdef]; grind
  have hlonn : 0 ≤ lo := by rw [← hlodef]; omega
  have hlogele : lo ≤ S2 := by rw [← hlodef]; omega
  have hlo3A : lo ≤ 3 * A := by rw [← hlodef, ← hAdef]; omega
  have hargle : 2 * S2 - S1 ≤ lo := by rw [← hlodef]; omega
  have hlohi : lo ≤ hi := by rw [← hlodef, ← hhidef]; omega
  have hinn : 0 ≤ hi := by rw [← hhidef]; omega
  have hhiS2 : hi ≤ S2 := by rw [← hhidef]; omega
  have hhi3A : hi ≤ 3 * A := by rw [← hhidef]; omega
  have hilo_or : L * lo ≤ L * S2 - l * s ∨ L * lo = 0 := by
    have h := lo_mul_le_or hfeas_copy hle
    rw [hlodef, hsdef] at h
    exact h
  have hbound_lo : 0 ≤ lo ∧ 3 * lo ≤ 3 * S2 ∧ lo ≤ 3 * (D - S1 + S2) ∧
      3 * (2 * S2 - S1) ≤ 3 * lo := by
    rw [hAdef]
    refine ⟨hlonn, Int.mul_le_mul_of_nonneg_left hlogele (by omega),
      hlo3A, Int.mul_le_mul_of_nonneg_left hargle (by omega)⟩
  have hbound_hi : 0 ≤ hi ∧ 3 * hi ≤ 3 * S2 ∧ hi ≤ 3 * (D - S1 + S2) ∧
      3 * (2 * S2 - S1) ≤ 3 * hi := by
    rw [hAdef]
    have harghi : 2 * S2 - S1 ≤ hi := by omega
    refine ⟨hinn, Int.mul_le_mul_of_nonneg_left hhiS2 (by omega),
      hhi3A, Int.mul_le_mul_of_nonneg_left harghi (by omega)⟩
  refine ⟨?_, ?_, ?_⟩
  · have hVcases : V3Det D S1 S2 l L = val3Esc D l ∨
        V3Det D S1 S2 l L = val3Unam D S1 S2 l L ∨
        V3Det D S1 S2 l L = val3Maj S1 S2 L := by
      unfold V3Det; omega
    rcases hVcases with hVc | hVc | hVc
    · refine ⟨1, fun _ => 0, ⟨by decide, fun j => Or.inl rfl⟩, ?_⟩
      intro K hKpos w hwfeas
      obtain ⟨h12, h03, h23, h0123, h123⟩ := w4_sums hwfeas
      have hrisk : scaledRisk 1 (fun _ : Fin 2 => (0 : Int)) l L w = l * (K * D) := by
        rw [scaledRisk_four]
        grind
      rw [hrisk, hVc]
      have heq : (3 : Int) * (l * (K * D)) = 1 * (K * val3Esc D l) := by
        unfold val3Esc; grind
      omega
    · refine ⟨1, fun j => (j.val : Int), ⟨by decide, ?_⟩, ?_⟩
      · intro j
        have hj2 : j.val < 2 := j.isLt
        by_cases hj0 : j.val = 0
        · left
          simp [hj0]
        · right
          have hj1 : j.val = 1 := by omega
          simp [hj1]
      · intro K hKpos w hwfeas
        obtain ⟨h12, h03, h23, h0123, h123⟩ := w4_sums hwfeas
        have h12s : w 1 + w 2 = K * s := by
          have heq : K * S1 - K * S2 = K * s := by rw [← hsdef]; grind
          omega
        have h03s : w 0 + w 3 = K * A := by
          have heq : K * D - K * S1 + K * S2 = K * A := by rw [← hAdef]; grind
          omega
        have hw0nn : 0 ≤ w 0 := hwfeas.1 0
        have hw1nn : 0 ≤ w 1 := hwfeas.1 1
        have hw2nn : 0 ≤ w 2 := hwfeas.1 2
        have hw3nn : 0 ≤ w 3 := hwfeas.1 3
        have hrisk : scaledRisk 1 (fun j : Fin 2 => (j.val : Int)) l L w =
            L * w 3 + l * (K * s) := by
          rw [scaledRisk_four]
          simp only [Fin.val_zero, Fin.val_one]
          grind
        rw [hrisk, hVc]
        have h3w3 : 3 * w 3 ≤ K * hi := by
          by_cases hcase : S2 ≤ 3 * A
          · have hhi_eq : hi = S2 := by rw [← hhidef]; omega
            rw [hhi_eq]; omega
          · have hhi_eq : hi = 3 * A := by rw [← hhidef]; omega
            rw [hhi_eq]
            have heq : K * (3 * A) = 3 * (K * A) := by grind
            omega
        have hmul : L * (3 * w 3) ≤ L * (K * hi) :=
          Int.mul_le_mul_of_nonneg_left h3w3 hLnn
        have hunam_eq : 1 * (K * val3Unam D S1 S2 l L) =
            L * (K * hi) + 3 * (l * (K * s)) := by
          unfold val3Unam
          rw [hAdef, hsdef, ← hhidef]; grind
        rw [hunam_eq]
        have heq : (3 : Int) * (L * w 3) = L * (3 * w 3) := by grind
        omega
    · refine ⟨1, fun _ => 1, ⟨by decide, fun j => Or.inr rfl⟩, ?_⟩
      intro K hKpos w hwfeas
      obtain ⟨h12, h03, h23, h0123, h123⟩ := w4_sums hwfeas
      have hw1nn : 0 ≤ w 1 := hwfeas.1 1
      have hw3nn : 0 ≤ w 3 := hwfeas.1 3
      have hrisk : scaledRisk 1 (fun _ : Fin 2 => (1 : Int)) l L w = L * (w 2 + w 3) := by
        rw [scaledRisk_four]
        grind
      rw [hrisk, hVc]
      have hlo3 : K * lo ≤ 3 * w 3 := by
        have hident : 2 * (K * S2) - K * S1 ≤ 3 * w 3 := by omega
        have heqarg : K * (2 * S2 - S1) = 2 * (K * S2) - K * S1 := by grind
        by_cases hcase : 2 * S2 - S1 ≤ 0
        · have hlo_eq : lo = 0 := by rw [← hlodef]; omega
          rw [hlo_eq]; omega
        · have hlo_eq : lo = 2 * S2 - S1 := by rw [← hlodef]; omega
          rw [hlo_eq]; omega
      have h3t : 3 * (w 2 + w 3) ≤ 3 * (K * S2) - 2 * (K * lo) := by omega
      have hmul : L * (3 * (w 2 + w 3)) ≤ L * (3 * (K * S2) - 2 * (K * lo)) :=
        Int.mul_le_mul_of_nonneg_left h3t hLnn
      have hmaj_eq : 1 * (K * val3Maj S1 S2 L) =
          L * (3 * (K * S2) - 2 * (K * lo)) := by
        unfold val3Maj
        rw [hlodef]; grind
      rw [hmaj_eq]
      have heq : (3 : Int) * (L * (w 2 + w 3)) = L * (3 * (w 2 + w 3)) := by grind
      omega
  · intro Q a hdet
    have hQpos : 0 < Q := hdet.1
    have hQnn : 0 ≤ Q := by omega
    have hi0 : (0 : Fin 2).val < 2 := by omega
    have hi1 : (1 : Fin 2).val < 2 := by omega
    have hfinal : ∀ (T C : Int), V3Det D S1 S2 l L ≤ C →
        scaledRisk Q a l L (w4Of D S1 S2 3 T) = Q * C →
        Q * (3 * V3Det D S1 S2 l L) ≤ 3 * scaledRisk Q a l L (w4Of D S1 S2 3 T) := by
      intro T C hC hrisk
      rw [hrisk]
      have hmul : Q * V3Det D S1 S2 l L ≤ Q * C :=
        Int.mul_le_mul_of_nonneg_left hC hQnn
      have hmul3 : 3 * (Q * V3Det D S1 S2 l L) ≤ 3 * (Q * C) :=
        Int.mul_le_mul_of_nonneg_left hmul (by omega)
      have heq : Q * (3 * V3Det D S1 S2 l L) = 3 * (Q * V3Det D S1 S2 l L) := by grind
      omega
    have ha0cases : a 0 = 0 ∨ a 0 = Q := hdet.2 0
    have ha1cases : a 1 = 0 ∨ a 1 = Q := hdet.2 1
    rcases ha0cases with ha0 | ha0 <;> rcases ha1cases with ha1 | ha1
    · obtain ⟨hwfeas, hw0v, hw1v, hw2v, hw3v⟩ :=
        w4Of_feasible (D := D) (S1 := S1) (S2 := S2) (K := 3) (T := lo)
          hbound_lo.1 hbound_lo.2.1 hbound_lo.2.2.1 hbound_lo.2.2.2
      refine ⟨w4Of D S1 S2 3 lo, hwfeas, hfinal lo (3 * l * D) ?_ ?_⟩
      · have h : V3Det D S1 S2 l L ≤ val3Esc D l := by
          unfold V3Det; omega
        unfold val3Esc at h; exact h
      · rw [scaledRisk_four, hw0v, hw1v, hw2v, hw3v, ha0, ha1, hAdef, hsdef]; grind
    · obtain ⟨hwfeas, hw0v, hw1v, hw2v, hw3v⟩ :=
        w4Of_feasible (D := D) (S1 := S1) (S2 := S2) (K := 3) (T := hi)
          hbound_hi.1 hbound_hi.2.1 hbound_hi.2.2.1 hbound_hi.2.2.2
      refine ⟨w4Of D S1 S2 3 hi, hwfeas, hfinal hi (L * hi + 3 * (l * s)) ?_ ?_⟩
      · have h : V3Det D S1 S2 l L ≤ val3Unam D S1 S2 l L := by
          unfold V3Det; omega
        have heq : val3Unam D S1 S2 l L = L * hi + 3 * (l * s) := by
          unfold val3Unam
          rw [hAdef, hsdef, ← hhidef]; grind
        omega
      · rw [scaledRisk_four, hw0v, hw1v, hw2v, hw3v, ha0, ha1, hAdef, hsdef]; grind
    · obtain ⟨hwfeas, hw0v, hw1v, hw2v, hw3v⟩ :=
        w4Of_feasible (D := D) (S1 := S1) (S2 := S2) (K := 3) (T := lo)
          hbound_lo.1 hbound_lo.2.1 hbound_lo.2.2.1 hbound_lo.2.2.2
      refine ⟨w4Of D S1 S2 3 lo, hwfeas,
        hfinal lo (L * (3 * S2 - 3 * lo) + 3 * (l * A)) ?_ ?_⟩
      · by_cases hcase : L * lo ≤ L * S2 - l * s
        · have hVesc : V3Det D S1 S2 l L ≤ 3 * l * D := by
            have h : V3Det D S1 S2 l L ≤ val3Esc D l := by
              unfold V3Det; omega
            unfold val3Esc at h; exact h
          have hge : 3 * l * D ≤ L * (3 * S2 - 3 * lo) + 3 * (l * A) := by
            have heqdiff : (L * (3 * S2 - 3 * lo) + 3 * (l * A)) - 3 * l * D =
                3 * ((L * S2 - l * s) - L * lo) := by
              rw [← hsdef, ← hAdef]; grind
            omega
          omega
        · have hLlo0 : L * lo = 0 := by
            rcases hilo_or with h | h
            · omega
            · exact h
          have hVmaj : V3Det D S1 S2 l L ≤ L * (3 * S2 - 2 * lo) := by
            have h : V3Det D S1 S2 l L ≤ val3Maj S1 S2 L := by
              unfold V3Det; omega
            have heq : val3Maj S1 S2 L = L * (3 * S2 - 2 * lo) := by
              unfold val3Maj
              rw [hlodef]
            omega
          have hge : L * (3 * S2 - 2 * lo) ≤ L * (3 * S2 - 3 * lo) + 3 * (l * A) := by
            have heqdiff : (L * (3 * S2 - 3 * lo) + 3 * (l * A)) - L * (3 * S2 - 2 * lo) =
                3 * (l * A) - L * lo := by grind
            have hnn : 0 ≤ 3 * (l * A) :=
              Int.mul_nonneg (by omega) (Int.mul_nonneg hl0 hAnn)
            omega
          omega
      · rw [scaledRisk_four, hw0v, hw1v, hw2v, hw3v, ha0, ha1, hAdef, hsdef]; grind
    · obtain ⟨hwfeas, hw0v, hw1v, hw2v, hw3v⟩ :=
        w4Of_feasible (D := D) (S1 := S1) (S2 := S2) (K := 3) (T := lo)
          hbound_lo.1 hbound_lo.2.1 hbound_lo.2.2.1 hbound_lo.2.2.2
      refine ⟨w4Of D S1 S2 3 lo, hwfeas, hfinal lo (L * (3 * S2 - 2 * lo)) ?_ ?_⟩
      · have h : V3Det D S1 S2 l L ≤ val3Maj S1 S2 L := by
          unfold V3Det; omega
        have heq : val3Maj S1 S2 L = L * (3 * S2 - 2 * lo) := by
          unfold val3Maj
          rw [hlodef]
        omega
      · rw [scaledRisk_four, hw0v, hw1v, hw2v, hw3v, ha0, ha1, hAdef, hsdef]; grind
  · have hminiff : (V3Minimax D S1 S2 l L < V3Det D S1 S2 l L ↔
        val3Rand S1 S2 l L < V3Det D S1 S2 l L) := by
      unfold V3Minimax; omega
    have hrandiff : (val3Rand S1 S2 l L < V3Det D S1 S2 l L ↔
        L * lo < L * S2 - l * s ∧ L * S2 - l * s < min (L * hi) (3 * l * A)) := by
      unfold V3Det val3Esc val3Unam val3Maj val3Rand
      rw [hAdef, hsdef, hlodef, ← hhidef]
      have heqesc : 3 * l * D = 3 * (l * s) + 3 * l * A := by
        rw [← hsdef, ← hAdef]; grind
      have heqmaj : L * (3 * S2 - 2 * lo) = 3 * (L * S2) - 2 * (L * lo) := by grind
      have heq3s : 3 * l * s = 3 * (l * s) := by grind
      have heq2s : 2 * l * s = 2 * (l * s) := by grind
      omega
    exact hminiff.trans hrandiff

end CorrelatedJudges
