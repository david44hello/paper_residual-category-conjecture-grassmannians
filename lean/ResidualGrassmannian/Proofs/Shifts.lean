-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Proofs.Basic
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Exchanging one residue class, and shifts of the lexicographic order

Moving one residue class of a periodic set changes the count on an initial segment of a period by
at most one, which gives the two height identities. For the two lexicographic-shift lemmas: under
strict starting order `LexLT A B` with `qA, pB, qB < pA` (`lemma_2_2_3_left`), exchanging `pA` for
`qA` in `A` and `pB` for `qB` in `B` preserves `LexLT`; under weak starting order
`A = B ∨ LexLT A B` with `pB, qA, pA < qB` (`lemma_2_2_3_right`), the exchange yields strict
`LexLT`.
-/

@[expose] public section

namespace ResidualGrassmannian

open Finset

variable {k n : ℕ}

/-! ## Helper lemmas -/

theorem shifts_eq_of_dvd {s t : ℤ} (h : (n : ℤ) ∣ s - t) (h1 : s - t < n) (h2 : t - s < n) :
    s = t := by
  have h0 : s - t = 0 := Int.eq_zero_of_abs_lt_dvd h (abs_lt.mpr ⟨by linarith, h1⟩)
  linarith

theorem shifts_mem_exchange {Z : Set ℤ} {p q r : ℤ} :
    r ∈ exchange n Z p q ↔ (r ∈ Z ∧ ¬ (n : ℤ) ∣ r - p) ∨ (n : ℤ) ∣ r - q := Iff.rfl

theorem shifts_count_mem {Z : Set ℤ} {p r : ℤ} (hp : p ∈ Z) (hpr : p < r) :
    count Z p r = 1 + count Z (p + 1) r := by
  rw [count_add Z (show p ≤ p + 1 by linarith) (show p + 1 ≤ r by linarith),
    count_succ Z le_rfl, count_self, ite_eq_left hp]
  ring

theorem shifts_count_notMem {Z : Set ℤ} {p r : ℤ} (hp : p ∉ Z) (hpr : p < r) :
    count Z p r = count Z (p + 1) r := by
  rw [count_add Z (show p ≤ p + 1 by linarith) (show p + 1 ≤ r by linarith),
    count_succ Z le_rfl, count_self, ite_eq_right hp]
  ring

/-- If `Z` contains `p` but not `q`, `Z'` contains `q` but not `p`, and the two sets agree
elsewhere on `[p, r)`, then the counts on `[p, r)` differ by one before `q` and agree after. -/
theorem shifts_count_exchange {Z Z' : Set ℤ} {p q r : ℤ} (hp : p ∈ Z) (hq : q ∉ Z)
    (hp' : p ∉ Z') (hq' : q ∈ Z') (hpq : p < q) (hpr : p < r)
    (h : ∀ s, p < s → s < r → s ≠ q → (s ∈ Z' ↔ s ∈ Z)) :
    count Z' p r = if r ≤ q then count Z p r - 1 else count Z p r := by
  rw [shifts_count_mem hp hpr, shifts_count_notMem hp' hpr]
  split_ifs with hrq
  · rw [count_congr (Z := Z') (Z' := Z) fun s h1 h2 => h s (by linarith) h2 (by lia)]
    ring
  · have hqr : q < r := not_le.mp hrq
    rw [count_add Z' (show p + 1 ≤ q by linarith) hqr.le,
      count_add Z (show p + 1 ≤ q by linarith) hqr.le,
      shifts_count_mem hq' hqr, shifts_count_notMem hq hqr,
      count_congr (Z := Z') (Z' := Z) fun s h1 h2 => h s (by linarith) (by linarith) (by lia),
      count_congr (Z := Z') (Z' := Z) fun s h1 h2 => h s (by linarith) h2 (by lia)]
    ring

theorem shifts_exchange_add {Z : Set ℤ} (hZ : IsPeriodicSet k n Z) (p q r : ℤ) :
    r + n ∈ exchange n Z p q ↔ r ∈ exchange n Z p q := by
  have key : ∀ t : ℤ, (n : ℤ) ∣ r + n - t ↔ (n : ℤ) ∣ r - t := fun t => by
    rw [show r + n - t = (r - t) + n by ring]
    exact dvd_add_left dvd_rfl
  rw [shifts_mem_exchange, shifts_mem_exchange, hZ.periodic, key, key]

/-- A set with period `n` and `k` elements in one window of length `n` is a periodic set. -/
theorem shifts_periodic_of_window {Z : Set ℤ} (hZ : ∀ r : ℤ, r + n ∈ Z ↔ r ∈ Z) {a : ℤ}
    (ha : count Z a (a + n) = k) : IsPeriodicSet k n Z := by
  have h1 : IsPeriodicSet (count Z 0 n).toNat n Z :=
    ⟨hZ, (Int.toNat_of_nonneg (count_nonneg Z 0 n)).symm⟩
  have h2 := h1.count_window a
  rw [Int.toNat_of_nonneg (count_nonneg Z 0 n)] at h2
  exact ⟨hZ, h2.symm.trans ha⟩

/-! ## The height identities -/

/-- Lemma 2.2(2), first identity: moving the class of `p ∈ Z` to `q ∈ (p, p + n)`, `q ∉ Z`, lowers
the height by `n` on `[p + 1, q]` and does not change it on `[q + 1, p + n]`, relative to `p`. -/
theorem lemma_2_2_2_right_proof (hkn : k < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z) {p q : ℤ}
    (hp : p ∈ Z) (hq : q ∉ Z) (hpq : p < q) (hqn : q < p + n) :
    IsPeriodicSet k n (exchange n Z p q) ∧ ∀ r, p + 1 ≤ r → r ≤ p + n →
      height k n (exchange n Z p q) r -
          (height k n (exchange n Z p q) p - height k n Z p) =
        if r ≤ q then height k n Z r - n else height k n Z r := by
  have hp' : p ∉ exchange n Z p q := by
    rintro (⟨-, h⟩ | h)
    · exact h (by simp)
    · have := shifts_eq_of_dvd h (by linarith) (by linarith)
      linarith
  have hq' : q ∈ exchange n Z p q := Or.inr (by simp)
  have hc : ∀ r, p + 1 ≤ r → r ≤ p + n → count (exchange n Z p q) p r =
      if r ≤ q then count Z p r - 1 else count Z p r := by
    intro r h1 h2
    refine shifts_count_exchange hp hq hp' hq' hpq (by linarith) fun s hs1 hs2 hsq => ?_
    have hsp : ¬ (n : ℤ) ∣ s - p := fun h => by
      have := shifts_eq_of_dvd h (by linarith) (by linarith)
      linarith
    have hsq' : ¬ (n : ℤ) ∣ s - q := fun h =>
      hsq (shifts_eq_of_dvd h (by linarith) (by linarith))
    simp [shifts_mem_exchange, hsp, hsq']
  refine ⟨shifts_periodic_of_window (shifts_exchange_add hZ p q) (a := p) ?_, ?_⟩
  · rw [hc _ (by linarith) le_rfl, ite_eq_right (by linarith), hZ.count_window]
  · intro r h1 h2
    have e1 := height_sub k n (exchange n Z p q) (show p ≤ r by linarith)
    have e2 := height_sub k n Z (show p ≤ r by linarith)
    rw [hc r h1 h2] at e1
    split_ifs at e1 ⊢ <;> linarith

/-- Lemma 2.2(2), second identity: moving the class of `q ∈ Z` to `p ∈ (q - n, q)`, `p ∉ Z`, raises
the height by `n` on `[p + 1, q]` and does not change it on `[q + 1, p + n]`, relative to `p`. -/
theorem lemma_2_2_2_left_proof (hkn : k < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z) {p q : ℤ}
    (hq : q ∈ Z) (hp : p ∉ Z) (hpq : p < q) (hqn : q < p + n) :
    IsPeriodicSet k n (exchange n Z q p) ∧ ∀ r, p + 1 ≤ r → r ≤ p + n →
      height k n (exchange n Z q p) r -
          (height k n (exchange n Z q p) p - height k n Z p) =
        if r ≤ q then height k n Z r + n else height k n Z r := by
  have hq' : q ∉ exchange n Z q p := by
    rintro (⟨-, h⟩ | h)
    · exact h (by simp)
    · have := shifts_eq_of_dvd h (by linarith) (by linarith)
      linarith
  have hp' : p ∈ exchange n Z q p := Or.inr (by simp)
  have hc : ∀ r, p + 1 ≤ r → r ≤ p + n → count Z p r =
      if r ≤ q then count (exchange n Z q p) p r - 1 else count (exchange n Z q p) p r := by
    intro r h1 h2
    refine shifts_count_exchange hp' hq' hp hq hpq (by linarith) fun s hs1 hs2 hsq => ?_
    have hsp : ¬ (n : ℤ) ∣ s - p := fun h => by
      have := shifts_eq_of_dvd h (by linarith) (by linarith)
      linarith
    have hsq' : ¬ (n : ℤ) ∣ s - q := fun h =>
      hsq (shifts_eq_of_dvd h (by linarith) (by linarith))
    simp [shifts_mem_exchange, hsp, hsq']
  refine ⟨shifts_periodic_of_window (shifts_exchange_add hZ q p) (a := p) ?_, ?_⟩
  · have h := hc _ (by linarith) le_rfl
    rw [ite_eq_right (by linarith), hZ.count_window] at h
    exact h.symm
  · intro r h1 h2
    have e1 := height_sub k n (exchange n Z q p) (show p ≤ r by linarith)
    have e2 := height_sub k n Z (show p ≤ r by linarith)
    rw [hc r h1 h2] at e2
    split_ifs at e2 ⊢ <;> linarith

/-! ## Shifts of the lexicographic order -/

/-- Lemma 2.2(3), left shift. -/
theorem lemma_2_2_3_left_proof {A B : Finset ℤ} {pA qA pB qB : ℤ} (hpA : pA ∈ A) (hqA : qA ∉ A)
    (hpB : pB ∈ B) (hqB : qB ∉ B) (hAB : LexLT A B) (h1 : qA < pA) (h2 : pB < pA)
    (h3 : qB < pA) :
    LexLT (insert qA (A.erase pA)) (insert qB (B.erase pB)) := by
  obtain ⟨r, hrB, hrA, hr⟩ := hAB
  rcases lt_trichotomy r pA with h | h | h
  · refine ⟨pA, ?_, ?_, fun s hs => ?_⟩
    · simp [(hr pA h).1 hpA, h2.ne']
    · simp [h1.ne']
    · have e1 : s ≠ qA := by lia
      have e2 : s ≠ pA := by lia
      have e3 : s ≠ qB := by lia
      have e4 : s ≠ pB := by lia
      simp [e1, e2, e3, e4, hr s (by linarith)]
  · exact absurd (h ▸ hpA) hrA
  · refine ⟨r, ?_, ?_, fun s hs => ?_⟩
    · have e4 : r ≠ pB := by lia
      simp [e4, hrB]
    · have e1 : r ≠ qA := by lia
      simp [e1, hrA]
    · have e1 : s ≠ qA := by lia
      have e2 : s ≠ pA := by lia
      have e3 : s ≠ qB := by lia
      have e4 : s ≠ pB := by lia
      simp [e1, e2, e3, e4, hr s hs]

/-- Lemma 2.2(3), right shift. -/
theorem lemma_2_2_3_right_proof {A B : Finset ℤ} {pA qA pB qB : ℤ} (hpA : pA ∈ A) (hqA : qA ∉ A)
    (hpB : pB ∈ B) (hqB : qB ∉ B) (hAB : A = B ∨ LexLT A B) (h1 : pB < qB) (h2 : qA < qB)
    (h3 : pA < qB) :
    LexLT (insert qA (A.erase pA)) (insert qB (B.erase pB)) := by
  -- if the sets agree from `qB` on, then `qB` is the new witness
  have key : (∀ s, qB ≤ s → (s ∈ A ↔ s ∈ B)) →
      LexLT (insert qA (A.erase pA)) (insert qB (B.erase pB)) := by
    intro h
    refine ⟨qB, by simp, ?_, fun s hs => ?_⟩
    · have e1 : qB ≠ qA := by lia
      simp [e1, h qB le_rfl, hqB]
    · have e1 : s ≠ qA := by lia
      have e2 : s ≠ pA := by lia
      have e3 : s ≠ qB := by lia
      have e4 : s ≠ pB := by lia
      simp [e1, e2, e3, e4, h s hs.le]
  rcases hAB with rfl | ⟨r, hrB, hrA, hr⟩
  · exact key fun _ _ => Iff.rfl
  rcases lt_trichotomy r qB with h | h | h
  · exact key fun s hs => hr s (by linarith)
  · exact absurd (h ▸ hrB) hqB
  · refine ⟨r, ?_, ?_, fun s hs => ?_⟩
    · have e4 : r ≠ pB := by lia
      simp [e4, hrB]
    · have e1 : r ≠ qA := by lia
      simp [e1, hrA]
    · have e1 : s ≠ qA := by lia
      have e2 : s ≠ pA := by lia
      have e3 : s ≠ qB := by lia
      have e4 : s ≠ pB := by lia
      simp [e1, e2, e3, e4, hr s hs]

end ResidualGrassmannian
