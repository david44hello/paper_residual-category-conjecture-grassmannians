-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Proofs.Basic
public import ResidualGrassmannian.Proofs.MinLex
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Short diagrams in the covered families

Write `g = gcd(k, n)`, `k = g k₀`, `n = g n₀`, and let `p = m n₀` be the minimal period of a short
periodic set `Z` with `a*(Z) = 0`. The global minima of the height are multiples of `n₀`. If
`m = 1`, the largest one is `n - p`. Otherwise `k₀ = 1` or `n₀ - k₀ = 1` in all covered cases, and
`-n₀` is not a global minimum: if it were, the last `n₀` positions before `0` would carry the
lexicographically largest pattern that can precede a global minimum, so by minimality of the
diagram at `0` the same pattern would precede every global minimum, and `Z` would have period `n₀`.
The few remaining positions of the minima are treated one by one.
-/

@[expose] public section

namespace ResidualGrassmannian

open Finset

variable {k n : ℕ}

/-! ## Arithmetic of the covered families -/

/-- In a covered family with `gcd(k, n) = m d` and `d > 1`, either `m = 1`, or `k₀` is `1` or
`n₀ - 1` and `m ≤ 3`, or `m = 4` and `(k₀, n₀) = (1, 2)`. -/
theorem coveredFamilies_arith {k₀ n₀ m d : ℕ} (hk₀ : 0 < k₀) (hkn₀ : k₀ < n₀)
    (hcop : Nat.Coprime k₀ n₀) (hm : 0 < m) (hd : 1 < d)
    (hg : Nat.gcd (m * d * k₀) (m * d * n₀) = m * d)
    (hc : Covered (m * d * k₀) (m * d * n₀)) :
    m = 1 ∨ ((k₀ = 1 ∨ k₀ + 1 = n₀) ∧ (m = 2 ∨ m = 3 ∨ (m = 4 ∧ n₀ = 2 ∧ k₀ = 1))) := by
  rcases Nat.lt_or_ge 1 m with hm1 | hm1
  swap
  · left; omega
  right
  unfold Covered at hc
  rw [hg] at hc
  rcases hc with hprime | hone | hmin | hle
  · exact absurd hprime (Nat.not_prime_mul (by omega) (by omega))
  · have : 2 * 2 ≤ m * d := Nat.mul_le_mul hm1 hd
    omega
  · rw [← Nat.mul_sub, Nat.mul_min_mul_left] at hmin
    obtain ⟨a, ha⟩ : ∃ a, a = min k₀ (n₀ - k₀) := ⟨_, rfl⟩
    rw [← ha] at hmin
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmin
    have ha1 : 1 ≤ a := by omega
    have h9 : m * d * a ≤ 9 := by omega
    have hmd : m * d ≤ 9 := le_trans (Nat.le_mul_of_pos_right _ ha1) h9
    have hm4 : m ≤ 4 := by nlinarith
    have hd4 : d ≤ 4 := by nlinarith
    have ha2 : a ≤ 2 := by nlinarith [Nat.mul_le_mul hm1 hd]
    have key : a = 1 ∧ m ≤ 3 := by
      clear ha hg hcop
      interval_cases m <;> interval_cases d <;> interval_cases a <;> omega
    omega
  · have hmd4 : 2 * 2 ≤ m * d := Nat.mul_le_mul hm1 hd
    have hn4 : n₀ ≤ 4 := by nlinarith
    have hmd : m * d ≤ 9 := by nlinarith
    have hm4 : m ≤ 4 := by nlinarith
    have hd4 : d ≤ 4 := by nlinarith
    interval_cases n₀ <;> interval_cases k₀ <;> interval_cases m <;> interval_cases d <;>
      simp_all

/-! ## Positions next to a global minimum -/

variable {Z : Set ℤ}

theorem coveredFamilies_min_mem (hk : 0 < k) {b : ℤ}
    (hb : ∀ s, height k n Z b ≤ height k n Z s) : b ∈ Z := by
  by_contra h
  have h1 := height_succ_notMem k n h
  have h2 := hb (b + 1)
  omega

theorem coveredFamilies_pred_notMem (hkn : k < n) {b : ℤ}
    (hb : ∀ s, height k n Z b ≤ height k n Z s) : b - 1 ∉ Z := by
  intro h
  have h1 := height_succ_mem k n h
  have h2 := hb (b - 1)
  rw [sub_add_cancel] at h1
  omega

/-- The diagram at `b` only depends on `b` modulo `n`. -/
theorem coveredFamilies_diagramAt_emod (hZ : IsPeriodicSet k n Z) (b : ℤ) :
    diagramAt n Z (b % n) = diagramAt n Z b := by
  ext r
  rw [mem_diagramAt, mem_diagramAt]
  have : r + b % n ∈ Z ↔ r + b ∈ Z := by
    apply hZ.mem_iff_of_dvd
    refine ⟨-(b / n), ?_⟩
    have := Int.emod_add_mul_ediv b n
    linarith
  rw [this]

/-- The diagram at `0 = a*` is at most the diagram at any global minimum. -/
theorem coveredFamilies_lex (hn : 0 < n) (hZ : IsPeriodicSet k n Z) (ha : aStar k n Z = 0) {b : ℤ}
    (hb : ∀ s, height k n Z b ≤ height k n Z s) :
    diagramAt n Z 0 = diagramAt n Z b ∨ LexLT (diagramAt n Z 0) (diagramAt n Z b) := by
  have h := aStar_lex hn hZ (emod_mem_minSet hn hZ hb)
  rwa [ha, coveredFamilies_diagramAt_emod hZ] at h

theorem coveredFamilies_mem_diagramAt (hZ : IsPeriodicSet k n Z) {b t : ℤ} (h1 : 1 ≤ t)
    (h2 : t ≤ n) : (n : ℤ) - t ∈ diagramAt n Z b ↔ b - t ∈ Z := by
  rw [mem_diagramAt, ← hZ.periodic (b - t)]
  have : (n : ℤ) - t + b = b - t + n := by ring
  rw [this]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨⟨by omega, by omega⟩, h⟩

/-- If the last `q` positions before the global minimum `b` form a subpattern of those before
`0 = a*`, then the two patterns agree. -/
theorem coveredFamilies_agree (hn : 0 < n) (hZ : IsPeriodicSet k n Z) (ha : aStar k n Z = 0)
    {b : ℤ} (hb : ∀ s, height k n Z b ≤ height k n Z s) {q : ℤ} (hq : q ≤ n)
    (hsub : ∀ t : ℤ, 1 ≤ t → t ≤ q → b - t ∈ Z → 0 - t ∈ Z) :
    ∀ t : ℤ, 1 ≤ t → t ≤ q → (b - t ∈ Z ↔ 0 - t ∈ Z) := by
  intro t h1 h2
  rw [← coveredFamilies_mem_diagramAt hZ h1 (h2.trans hq),
    ← coveredFamilies_mem_diagramAt (b := 0) hZ h1 (h2.trans hq)]
  rcases coveredFamilies_lex hn hZ ha hb with h | ⟨r, hrb, hr0, hr⟩
  · rw [h]
  · have hrange := (mem_diagramAt.1 hrb).1
    have hlt : r < n - q := by
      by_contra hge
      apply hr0
      have e : r = n - (n - r) := by ring
      rw [e] at hrb ⊢
      rw [coveredFamilies_mem_diagramAt hZ (by omega) (by omega)] at hrb ⊢
      exact hsub _ (by omega) (by omega) hrb
    exact (hr _ (by omega)).symm

/-- If the patterns before `b` and before `0` agree, so do the height differences. -/
theorem coveredFamilies_height_sub {b : ℤ} {q : ℕ}
    (h : ∀ t : ℤ, 1 ≤ t → t ≤ q → (b - t ∈ Z ↔ 0 - t ∈ Z)) :
    ∀ t : ℕ, t ≤ q → height k n Z (b - t) = height k n Z b + height k n Z (0 - t) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    have hiff := h ((t + 1 : ℕ) : ℤ) (by omega) (by omega)
    have e1 : b - ((t + 1 : ℕ) : ℤ) + 1 = b - t := by push_cast; ring
    have e2 : 0 - ((t + 1 : ℕ) : ℤ) + 1 = 0 - t := by push_cast; ring
    by_cases hm : b - ((t + 1 : ℕ) : ℤ) ∈ Z
    · have h1 := height_succ_mem k n hm
      have h2 := height_succ_mem k n (hiff.1 hm)
      rw [e1] at h1
      rw [e2] at h2
      omega
    · have h1 := height_succ_notMem k n hm
      have h2 := height_succ_notMem k n (fun h' => hm (hiff.2 h'))
      rw [e1] at h1
      rw [e2] at h2
      omega

/-! ## The extremal pattern -/

/-- For `k₀ = 1` or `n₀ - k₀ = 1`, if `0` and `-n₀` are global minima, then the pattern on
`[-n₀, 0)` contains the pattern on the `n₀` positions before any global minimum. -/
theorem coveredFamilies_sub {g k₀ n₀ : ℕ} (hg : 0 < g) (hk₀ : 0 < k₀) (hkn₀ : k₀ < n₀)
    (hk : k = g * k₀) (hn : n = g * n₀) (hcase : k₀ = 1 ∨ k₀ + 1 = n₀)
    (h0 : ∀ s, height k n Z 0 ≤ height k n Z s)
    (hlast : ∀ s, height k n Z (0 - n₀) ≤ height k n Z s)
    {b : ℤ} (hb : ∀ s, height k n Z b ≤ height k n Z s) :
    ∀ t : ℤ, 1 ≤ t → t ≤ n₀ → b - t ∈ Z → 0 - t ∈ Z := by
  intro t h1 h2 hmem
  have hkpos : 0 < k := by rw [hk]; positivity
  have hknlt : k < n := by rw [hk, hn]; exact Nat.mul_lt_mul_of_pos_left hkn₀ hg
  have hgz : (0 : ℤ) < g := by exact_mod_cast hg
  have hkz : (k : ℤ) = g * k₀ := by exact_mod_cast hk
  have hnz : (n : ℤ) = g * n₀ := by exact_mod_cast hn
  rcases hcase with hone | hone
  · -- the only element is at the left end
    have hd := height_sub k n Z (r := b - t) (s := b) (by omega)
    have hle := hb (b - t)
    have hcount : 1 ≤ count Z (b - t) b := by
      rw [count_add Z (show b - t ≤ b - t + 1 by omega) (show b - t + 1 ≤ b by omega),
        count_succ Z le_rfl, count_self, ite_eq_left hmem]
      have := count_nonneg Z (b - t + 1) b
      omega
    have hmul : (n : ℤ) * 1 ≤ n * count Z (b - t) b :=
      mul_le_mul_of_nonneg_left hcount (by omega)
    have hk1 : (k : ℤ) = g := by rw [hkz, hone]; simp
    have hfin : (g : ℤ) * n₀ ≤ g * t := by
      rw [← hnz, ← hk1]
      have : b - (b - t) = t := by ring
      rw [this] at hd
      linarith
    have ht : t = n₀ := le_antisymm h2 (le_of_mul_le_mul_left hfin hgz)
    rw [ht]
    exact coveredFamilies_min_mem hkpos hlast
  · -- all elements but the last one
    have ht1 : t ≠ 1 := by
      rintro rfl
      exact coveredFamilies_pred_notMem hknlt hb hmem
    by_contra hnot
    have hd := height_sub k n Z (r := 0 - (n₀ : ℤ)) (s := 0) (by omega)
    have heq : height k n Z 0 = height k n Z (0 - n₀) := le_antisymm (h0 _) (hlast _)
    have hcount : count Z (0 - (n₀ : ℤ)) 0 = k₀ := by
      have e : (0 : ℤ) - (0 - n₀) = n₀ := by ring
      rw [heq, sub_self, e] at hd
      have h3 : (n : ℤ) * count Z (0 - (n₀ : ℤ)) 0 = n * k₀ := by
        have : (k : ℤ) * n₀ = n * k₀ := by rw [hkz, hnz]; ring
        linarith
      exact mul_left_cancel₀ (by omega) h3
    have hpred := coveredFamilies_pred_notMem hknlt h0
    have c1 := count_add Z (a := 0 - (n₀ : ℤ)) (b := 0 - t) (c := 0) (by omega) (by omega)
    have c2 := count_add Z (a := 0 - t) (b := 0 - t + 1) (c := 0) (by omega) (by omega)
    have c3 := count_add Z (a := 0 - t + 1) (b := 0 - 1) (c := 0) (by omega) (by omega)
    have c4 := count_succ Z (le_refl (0 - t))
    have c5 := count_succ Z (le_refl ((0 : ℤ) - 1))
    rw [count_self, ite_eq_right hnot] at c4
    rw [count_self, ite_eq_right hpred, sub_add_cancel] at c5
    have c6 := count_le Z (a := 0 - (n₀ : ℤ)) (b := 0 - t) (by omega)
    have c7 := count_le Z (a := 0 - t + 1) (b := 0 - 1) (by omega)
    omega

/-- For `k₀ = 1` or `n₀ - k₀ = 1` and `a*(Z) = 0`: if `-n₀` is a global minimum, then `n₀` is a
period of `Z`. -/
theorem coveredFamilies_periodic {g k₀ n₀ : ℕ} (hg : 0 < g) (hk₀ : 0 < k₀) (hkn₀ : k₀ < n₀)
    (hk : k = g * k₀) (hn : n = g * n₀) (hcase : k₀ = 1 ∨ k₀ + 1 = n₀)
    (hZ : IsPeriodicSet k n Z) (ha : aStar k n Z = 0)
    (h0 : ∀ s, height k n Z 0 ≤ height k n Z s)
    (hlast : ∀ s, height k n Z (0 - n₀) ≤ height k n Z s) :
    ∀ r : ℤ, r + n₀ ∈ Z ↔ r ∈ Z := by
  have hnpos : 0 < n := by rw [hn]; exact Nat.mul_pos hg (by omega)
  have hn₀n : n₀ ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left _ hg
  have hagree : ∀ b : ℤ, (∀ s, height k n Z b ≤ height k n Z s) →
      ∀ t : ℤ, 1 ≤ t → t ≤ n₀ → (b - t ∈ Z ↔ 0 - t ∈ Z) := fun b hb =>
    coveredFamilies_agree hnpos hZ ha hb (by exact_mod_cast hn₀n)
      (coveredFamilies_sub hg hk₀ hkn₀ hk hn hcase h0 hlast hb)
  have heq : height k n Z (0 - n₀) = 0 := by
    have := le_antisymm (hlast 0) (h0 _)
    rwa [height_zero] at this
  have hmin : ∀ j : ℕ, ∀ s, height k n Z (-(j * n₀ : ℤ)) ≤ height k n Z s := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      have h1 := coveredFamilies_height_sub (k := k) (n := n) (hagree _ ih) n₀ le_rfl
      have e : -(((j + 1 : ℕ) : ℤ) * n₀) = -(j * n₀ : ℤ) - n₀ := by push_cast; ring
      rw [e, h1, heq, add_zero]
      exact ih
  intro r
  -- move `r` far to the left, and write it as `-(j + 1) n₀ - t` with `1 ≤ t ≤ n₀`
  have hn₀z : (0 : ℤ) < n₀ := by omega
  have hdiv := Int.emod_add_mul_ediv r n₀
  have hmod0 := Int.emod_nonneg r (ne_of_gt hn₀z)
  have hmod1 := Int.emod_lt_of_pos r hn₀z
  obtain ⟨N, hN⟩ : ∃ N : ℕ, r / n₀ + 2 ≤ N * g := by
    refine ⟨(r / n₀ + 2).toNat, ?_⟩
    have h1 : (r / n₀ + 2) ≤ ((r / n₀ + 2).toNat : ℤ) := Int.self_le_toNat _
    have h2 : ((r / n₀ + 2).toNat : ℤ) * 1 ≤ (r / n₀ + 2).toNat * g :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = N * g - (r / n₀ + 2) :=
    ⟨(N * g - (r / n₀ + 2)).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hnz : (n : ℤ) = g * n₀ := by exact_mod_cast hn
  have e1 : r + (-N : ℤ) * n = -(((j + 1 : ℕ) : ℤ) * n₀) - (n₀ - r % n₀) := by
    push_cast
    rw [hj, hnz]
    linear_combination -hdiv
  have e2 : r + n₀ + (-N : ℤ) * n = -((j : ℤ) * n₀) - (n₀ - r % n₀) := by
    rw [hj, hnz]
    linear_combination -hdiv
  rw [← hZ.mem_add_mul r (-N), ← hZ.mem_add_mul (r + n₀) (-N), e1, e2,
    hagree _ (hmin j) _ (by omega) (by omega), hagree _ (hmin (j + 1)) _ (by omega) (by omega)]

/-- For `n = 2 k`: if `b` and `b + 4` are global minima and `b + 2` is not, then `Z` contains
`b, b + 1` and not `b + 2, b + 3`. -/
theorem coveredFamilies_four (hk : 0 < k) (hn : n = 2 * k) {b : ℤ}
    (hb : ∀ s, height k n Z b ≤ height k n Z s)
    (hb4 : ∀ s, height k n Z (b + 4) ≤ height k n Z s)
    (hb2 : ¬ ∀ s, height k n Z (b + 2) ≤ height k n Z s) :
    b ∈ Z ∧ b + 1 ∈ Z ∧ b + 2 ∉ Z ∧ b + 3 ∉ Z := by
  have m0 := coveredFamilies_min_mem hk hb
  have m3 := coveredFamilies_pred_notMem (by omega) hb4
  have e3 : b + 4 - 1 = b + 3 := by ring
  rw [e3] at m3
  have h1 := height_succ_mem k n m0
  have h4 := height_succ_notMem k n m3
  have e4 : b + 3 + 1 = b + 4 := by ring
  have e2 : b + 1 + 1 = b + 2 := by ring
  have e3' : b + 2 + 1 = b + 3 := by ring
  rw [e4] at h4
  have heq : height k n Z (b + 4) = height k n Z b := le_antisymm (hb4 _) (hb _)
  have m1 : b + 1 ∈ Z := by
    by_contra hnot
    have h2 := height_succ_notMem k n hnot
    rw [e2] at h2
    apply hb2
    have : height k n Z (b + 2) = height k n Z b := by omega
    rw [this]
    exact hb
  have h2 := height_succ_mem k n m1
  rw [e2] at h2
  refine ⟨m0, m1, fun m2 => ?_, m3⟩
  have h3 := height_succ_mem k n m2
  rw [e3'] at h3
  omega

/-- For `n = 2 k` and a set of period `8`: if `0` and `4` are global minima and `2` and `6` are not,
then `4` is a period. -/
theorem coveredFamilies_period_four (hk : 0 < k) (hn : n = 2 * k)
    (hp : ∀ r : ℤ, r + (8 : ℕ) ∈ Z ↔ r ∈ Z)
    (hadd : ∀ r : ℤ, height k n Z (r + (8 : ℕ)) = height k n Z r)
    (h0 : ∀ s, height k n Z 0 ≤ height k n Z s)
    (h1 : ¬ ∀ s, height k n Z (((1 : ℕ) : ℤ) * (2 : ℕ)) ≤ height k n Z s)
    (h2 : ∀ s, height k n Z (((2 : ℕ) : ℤ) * (2 : ℕ)) ≤ height k n Z s)
    (h3 : ¬ ∀ s, height k n Z (((3 : ℕ) : ℤ) * (2 : ℕ)) ≤ height k n Z s) :
    ∀ r : ℤ, r + 4 ∈ Z ↔ r ∈ Z := by
  have e1 : ((1 : ℕ) : ℤ) * (2 : ℕ) = 0 + 2 := by norm_num
  have e2 : ((2 : ℕ) : ℤ) * (2 : ℕ) = 0 + 4 := by norm_num
  have e3 : ((3 : ℕ) : ℤ) * (2 : ℕ) = 0 + 4 + 2 := by norm_num
  have e4 : (0 : ℤ) + (8 : ℕ) = 0 + 4 + 4 := by norm_num
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  have h4 : ∀ s, height k n Z (0 + 4 + 4) ≤ height k n Z s := by
    rw [← e4, hadd]
    exact h0
  obtain ⟨a0, a1, a2, a3⟩ := coveredFamilies_four hk hn h0 h2 h1
  obtain ⟨a4, a5, a6, a7⟩ := coveredFamilies_four hk hn h2 h4 h3
  norm_num at a0 a1 a2 a3 a4 a5 a6 a7
  have hp8 : IsPeriodicSet (count Z 0 (8 : ℕ)).toNat 8 Z :=
    ⟨hp, (Int.toNat_of_nonneg (count_nonneg _ _ _)).symm⟩
  intro r
  have m1 : r ∈ Z ↔ r % 8 ∈ Z := hp8.mem_iff_of_dvd (by push_cast; omega)
  have m2 : r + 4 ∈ Z ↔ (r + 4) % 8 ∈ Z := hp8.mem_iff_of_dvd (by push_cast; omega)
  rw [m1, m2]
  have hr : r % 8 = 0 ∧ (r + 4) % 8 = 4 ∨ r % 8 = 1 ∧ (r + 4) % 8 = 5 ∨
      r % 8 = 2 ∧ (r + 4) % 8 = 6 ∨ r % 8 = 3 ∧ (r + 4) % 8 = 7 ∨
      r % 8 = 4 ∧ (r + 4) % 8 = 0 ∨ r % 8 = 5 ∧ (r + 4) % 8 = 1 ∨
      r % 8 = 6 ∧ (r + 4) % 8 = 2 ∨ r % 8 = 7 ∧ (r + 4) % 8 = 3 := by omega
  rcases hr with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rw [h, h']
  · exact iff_of_true a4 a0
  · exact iff_of_true a5 a1
  · exact iff_of_false a6 a2
  · exact iff_of_false a7 a3
  · exact iff_of_true a0 a4
  · exact iff_of_true a1 a5
  · exact iff_of_false a2 a6
  · exact iff_of_false a3 a7

/-! ## The covered families -/

/-- Lemma 5.1: in every covered family, each short diagram satisfies the hypothesis of
Proposition 4.2 or of Proposition 4.3. -/
theorem lemma_5_1_proof (hk : 0 < k) (hkn : k < n) (hc : Covered k n) {Z₀ : Set ℤ}
    (hZ : IsShort k n Z₀) :
    cMax k n Z₀ = n - period Z₀ ∨ ExtremalBlock k n Z₀ := by
  obtain ⟨hper, ha, hlt⟩ := hZ
  have hn : 0 < n := by omega
  obtain ⟨hp0, hpn, hp⟩ := hper.period_spec hn
  have hdvd : ∀ t : ℤ, (∀ r : ℤ, r + t ∈ Z₀ ↔ r ∈ Z₀) → (period Z₀ : ℤ) ∣ t :=
    fun t ht => hper.period_dvd hn ht
  have hadd := fun r => hper.height_add_period hn hpn hp r
  unfold ExtremalBlock
  generalize period Z₀ = p at *
  have h0mem : (0 : ℤ) ∈ minSet k n Z₀ := ha ▸ aStar_mem_minSet hn hper
  have h0 := (mem_minSet.1 h0mem).2
  -- write `k = g k₀`, `n = g n₀`, `p = m n₀`, `g = m d`
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd k n := ⟨_, rfl⟩
  have hg : 0 < g := hgdef ▸ Nat.gcd_pos_of_pos_left _ hk
  obtain ⟨k₀, hk₀⟩ : g ∣ k := hgdef ▸ Nat.gcd_dvd_left _ _
  obtain ⟨n₀, hn₀⟩ : g ∣ n := hgdef ▸ Nat.gcd_dvd_right _ _
  have hcop : Nat.Coprime k₀ n₀ := by
    have h1 : g * Nat.gcd k₀ n₀ = g * 1 := by
      rw [← Nat.gcd_mul_left, ← hk₀, ← hn₀, ← hgdef, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg h1
  have hk₀pos : 0 < k₀ := Nat.pos_of_ne_zero (by rintro rfl; simp at hk₀; omega)
  have hkn₀ : k₀ < n₀ := Nat.lt_of_mul_lt_mul_left (a := g) (by rw [← hk₀, ← hn₀]; exact hkn)
  have hquot : n / Nat.gcd k n = n₀ := by
    rw [← hgdef, hn₀]; exact Nat.mul_div_cancel_left _ hg
  rw [hquot]
  have hgz : (g : ℤ) ≠ 0 := by omega
  have hkz : (k : ℤ) = g * k₀ := by exact_mod_cast hk₀
  have hnz : (n : ℤ) = g * n₀ := by exact_mod_cast hn₀
  have hcopz : IsCoprime (n₀ : ℤ) (k₀ : ℤ) := Nat.isCoprime_iff_coprime.2 hcop.symm
  have hassoc : ∀ a b : ℤ, (g : ℤ) * a * b = g * (a * b) := fun a b => mul_assoc _ _ _
  have hdiv : ∀ x c : ℤ, (n : ℤ) * c = k * x → (n₀ : ℤ) ∣ x := by
    intro x c h
    have h1 : (n₀ : ℤ) * c = k₀ * x := by
      apply mul_left_cancel₀ hgz
      rwa [hkz, hnz, hassoc, hassoc] at h
    exact hcopz.dvd_of_dvd_mul_left ⟨c, h1.symm⟩
  have hmins : ∀ x ∈ minSet k n Z₀, (n₀ : ℤ) ∣ x := by
    intro x hx
    have h1 := count_of_mem_minSet h0mem hx (mem_minSet.1 hx).1.1
    rw [sub_zero] at h1
    exact hdiv x _ h1
  obtain ⟨m, hm⟩ : n₀ ∣ p := by
    have h1 := height_sub k n Z₀ (r := 0) (s := p) (by omega)
    have h2 := hadd 0
    rw [zero_add] at h2
    rw [h2, sub_self, sub_zero] at h1
    exact_mod_cast hdiv p (count Z₀ 0 p) (by linarith)
  have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
  obtain ⟨d, hd⟩ : m ∣ g := by
    apply Nat.dvd_of_mul_dvd_mul_left (k := n₀) (by omega)
    rw [← hm, mul_comm n₀ g, ← hn₀]
    exact hpn
  have hd1 : 1 < d := by
    by_contra hle
    have hd1 : d ≤ 1 := by omega
    have : g ≤ m := by rw [hd]; exact (Nat.mul_le_mul_left m hd1).trans (by simp)
    have : n ≤ p := by rw [hn₀, hm, mul_comm n₀ m]; exact Nat.mul_le_mul_right _ this
    omega
  have hpz : (p : ℤ) = n₀ * m := by exact_mod_cast hm
  have hn₀z : (0 : ℤ) < n₀ := by omega
  have harith := coveredFamilies_arith (m := m) (d := d) hk₀pos hkn₀ hcop hmpos hd1
    (by rw [← hd, ← hk₀, ← hn₀]; exact hgdef.symm) (by rw [← hd, ← hk₀, ← hn₀]; exact hc)
  rcases harith with hm1 | ⟨hcase, hmcases⟩
  · -- the period is `n₀`: all global minima are multiples of the period
    left
    rw [hm1, mul_one] at hm
    subst hm
    apply maxZ_eq
    · refine mem_minSet.2 ⟨⟨by omega, by omega⟩, ?_⟩
      have h1 := hadd (n - p)
      have h2 := hper.height_add hn 0
      rw [zero_add] at h2
      rw [sub_add_cancel, h2] at h1
      rw [← h1]
      exact h0
    · intro x hx
      obtain ⟨c, rfl⟩ := hmins x hx
      have hx1 := (mem_minSet.1 hx).1.2
      rw [hnz, mul_comm (g : ℤ)] at hx1 ⊢
      have hcg : c < g := lt_of_mul_lt_mul_left hx1 hn₀z.le
      have h1 : (p : ℤ) * c ≤ p * (g - 1) := mul_le_mul_of_nonneg_left (by omega) hn₀z.le
      linarith
  · -- `k₀ = 1` or `n₀ - k₀ = 1`
    right
    have hm2 : 2 ≤ m := by omega
    refine ⟨?_, ?_⟩
    · rcases hcase with h | h
      · left
        rw [hk₀, hn₀, h, mul_one]
        exact dvd_mul_right _ _
      · right
        have : n - k = g := by
          rw [hk₀, hn₀, ← Nat.mul_sub, ← h, Nat.add_sub_cancel_left, mul_one]
        rw [this, hn₀]
        exact dvd_mul_right _ _
    -- the last multiple of `n₀` in `[0, p)` is not a global minimum
    have hlast : ¬ ∀ s, height k n Z₀ ((m - 1 : ℤ) * n₀) ≤ height k n Z₀ s := by
      intro h
      have h1 := hadd (0 - n₀)
      have e : (0 : ℤ) - n₀ + p = (m - 1 : ℤ) * n₀ := by rw [hpz]; ring
      rw [e] at h1
      rw [h1] at h
      have h2 := hdvd _ (coveredFamilies_periodic hg hk₀pos hkn₀ hk₀ hn₀ hcase hper ha h0 h)
      have h3 := Int.le_of_dvd hn₀z h2
      rw [hpz] at h3
      have h4 : (n₀ : ℤ) * 2 ≤ n₀ * m := mul_le_mul_of_nonneg_left (by omega) hn₀z.le
      omega
    have hlast' : ∀ j : ℕ, j + 1 = m → ¬ ∀ s, height k n Z₀ ((j : ℤ) * n₀) ≤ height k n Z₀ s := by
      intro j hj
      have : (j : ℤ) = m - 1 := by omega
      rw [this]
      exact hlast
    -- it is enough to know which multiples of `n₀` are global minima
    have hfin : ∀ r : ℕ, 1 ≤ r → r ≤ m →
        (∀ j : ℕ, j < m → ((∀ s, height k n Z₀ (j * n₀ : ℤ) ≤ height k n Z₀ s) ↔ j < r)) →
        ∃ r : ℕ, 1 ≤ r ∧ (minSet k n Z₀).filter (· < (p : ℤ)) =
          (Finset.range r).image fun j : ℕ => (j : ℤ) * (n₀ : ℕ) := by
      intro r hr1 hrm h
      refine ⟨r, hr1, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hx, hxp⟩
        obtain ⟨c, rfl⟩ := hmins x hx
        have hx' := mem_minSet.1 hx
        have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_right hx'.1.1 hn₀z
        have hcm : c < m := by
          rw [hpz] at hxp
          exact lt_of_mul_lt_mul_left hxp hn₀z.le
        lift c to ℕ using hc0
        refine ⟨c, ?_, mul_comm _ _⟩
        rw [← h c (by omega), mul_comm (c : ℤ)]
        exact hx'.2
      · rintro ⟨j, hj, rfl⟩
        have hjp : (j : ℤ) * n₀ < p := by
          rw [hpz, mul_comm]
          exact mul_lt_mul_of_pos_left (by omega) hn₀z
        exact ⟨mem_minSet.2 ⟨⟨by positivity, by omega⟩, (h j (by omega)).2 hj⟩, hjp⟩
    have hzero : ∀ s, height k n Z₀ (((0 : ℕ) : ℤ) * n₀) ≤ height k n Z₀ s := by simpa using h0
    rcases hmcases with rfl | rfl | ⟨rfl, rfl, rfl⟩
    · -- `m = 2`
      have hl := hlast' 1 rfl
      refine hfin 1 le_rfl (by omega) fun j hj => ?_
      interval_cases j
      · simpa using h0
      · simpa using hl
    · -- `m = 3`
      have hl := hlast' 2 rfl
      by_cases h1 : ∀ s, height k n Z₀ (((1 : ℕ) : ℤ) * n₀) ≤ height k n Z₀ s
      · refine hfin 2 (by omega) (by omega) fun j hj => ?_
        interval_cases j
        · exact iff_of_true hzero (by omega)
        · exact iff_of_true h1 (by omega)
        · exact iff_of_false hl (by omega)
      · refine hfin 1 le_rfl (by omega) fun j hj => ?_
        interval_cases j
        · exact iff_of_true hzero (by omega)
        · exact iff_of_false h1 (by omega)
        · exact iff_of_false hl (by omega)
    · -- `m = 4` and `n₀ = 2`
      have hl := hlast' 3 rfl
      by_cases h1 : ∀ s, height k n Z₀ (((1 : ℕ) : ℤ) * (2 : ℕ)) ≤ height k n Z₀ s
      · by_cases h2 : ∀ s, height k n Z₀ (((2 : ℕ) : ℤ) * (2 : ℕ)) ≤ height k n Z₀ s
        · refine hfin 3 (by omega) (by omega) fun j hj => ?_
          interval_cases j
          · exact iff_of_true hzero (by omega)
          · exact iff_of_true h1 (by omega)
          · exact iff_of_true h2 (by omega)
          · exact iff_of_false hl (by omega)
        · refine hfin 2 (by omega) (by omega) fun j hj => ?_
          interval_cases j
          · exact iff_of_true hzero (by omega)
          · exact iff_of_true h1 (by omega)
          · exact iff_of_false h2 (by omega)
          · exact iff_of_false hl (by omega)
      · by_cases h2 : ∀ s, height k n Z₀ (((2 : ℕ) : ℤ) * (2 : ℕ)) ≤ height k n Z₀ s
        · -- both halves of `[0, 8)` carry the same pattern, so `4` is a period
          exfalso
          have hp8 : p = 8 := by omega
          subst hp8
          have hn2 : n = 2 * k := by rw [hn₀, hk₀]; ring
          have h4 := hdvd 4 (coveredFamilies_period_four hk hn2 hp hadd h0 h1 h2 hl)
          omega
        · refine hfin 1 le_rfl (by omega) fun j hj => ?_
          interval_cases j
          · exact iff_of_true hzero (by omega)
          · exact iff_of_false h1 (by omega)
          · exact iff_of_false h2 (by omega)
          · exact iff_of_false hl (by omega)

end ResidualGrassmannian
