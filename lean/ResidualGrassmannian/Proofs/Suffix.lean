-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Proofs.Basic
public import ResidualGrassmannian.Proofs.MinLex
public import ResidualGrassmannian.Proofs.BoxClosed
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ResidualGrassmannian

open Finset

variable {k n : ℕ}

/-! ## Elementary facts on short diagrams -/

/-- For a short diagram twice the minimal period is at most `n`. -/
theorem suffix_two_period_le (hn : 0 < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀) :
    2 * period Z₀ ≤ n := by
  obtain ⟨hp, ⟨m, hm⟩, -⟩ := hZ.periodicSet.period_spec hn
  have hlt := hZ.period_lt
  have hm2 : 2 ≤ m := by
    by_contra hcon
    have hm1 : m ≤ 1 := by omega
    have : period Z₀ * m ≤ period Z₀ * 1 := Nat.mul_le_mul_left _ hm1
    omega
  have : period Z₀ * 2 ≤ period Z₀ * m := Nat.mul_le_mul_left _ hm2
  omega

theorem suffix_zero_mem_minSet (hn : 0 < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀) :
    (0 : ℤ) ∈ minSet k n Z₀ := by
  have h := aStar_mem_minSet hn hZ.periodicSet
  rwa [hZ.aStar_eq] at h

/-- The last period start `n - p` is a global minimum. -/
theorem suffix_sub_period_mem_minSet (hn : 0 < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀) :
    (n : ℤ) - period Z₀ ∈ minSet k n Z₀ := by
  obtain ⟨hp, hpn, hper⟩ := hZ.periodicSet.period_spec hn
  have h0 := (mem_minSet.1 (suffix_zero_mem_minSet hn hZ)).2
  have hlt := hZ.period_lt
  have h1 := hZ.periodicSet.height_add_period hn hpn hper ((n : ℤ) - period Z₀)
  have h2 := hZ.periodicSet.height_add hn 0
  rw [sub_add_cancel] at h1
  rw [zero_add] at h2
  refine mem_minSet.2 ⟨by omega, fun s => ?_⟩
  rw [← h1, h2]
  exact h0 s

/-- Section 4: the starting vertex `H₀ = W(Z₀, p)` is a HEAD vertex of the box, with
`min H₀ = p ≤ n - p` and `m(H₀) = 0`. -/
theorem startVertex_head_proof (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀) :
    InBox k n (startVertex n Z₀) ∧ IsHead k n (startVertex n Z₀) ∧
      minZ (startVertex n Z₀) = period Z₀ ∧ (period Z₀ : ℤ) ≤ n - period Z₀ ∧
      lowMin k n (startVertex n Z₀) = 0 := by
  have hn : 0 < n := hk.trans hkn
  obtain ⟨hp, hpn, hper⟩ := hZ.periodicSet.period_spec hn
  have h2p := suffix_two_period_le hn hZ
  have h0 := suffix_zero_mem_minSet hn hZ
  have h0Z : (0 : ℤ) ∈ Z₀ := mem_of_mem_minSet hk h0
  have hpZ : (period Z₀ : ℤ) ∈ Z₀ := by
    have := (hper 0).2 h0Z
    rwa [zero_add] at this
  have hgen : gen n (startVertex n Z₀) = Z₀ := hZ.periodicSet.gen_window hn _
  have hmin : minZ (startVertex n Z₀) = period Z₀ := minZ_window hn hpZ
  refine ⟨⟨hZ.periodicSet.window_config _, by omega, ?_⟩, ?_, hmin, by omega, ?_⟩
  · rw [hgen, hmin]
    exact ⟨_, suffix_sub_period_mem_minSet hn hZ, by omega⟩
  · unfold IsHead
    rw [hgen, hmin, hZ.aStar_eq]
    omega
  · unfold lowMin
    have hmem : ∀ r, r ∈ lowSet k n (startVertex n Z₀) ↔
        r ∈ minSet k n Z₀ ∧ r < period Z₀ := by
      intro r
      unfold lowSet
      rw [Finset.mem_filter, hgen, hmin]
    refine minZ_eq ((hmem 0).2 ⟨h0, by omega⟩) fun x hx => ?_
    exact (mem_minSet.1 ((hmem x).1 hx).1).1.1

/-! ## The suffix invariant -/

theorem suffix_cMax_mem (hn : 0 < n) {Z₀ : Set ℤ} (hZ : IsPeriodicSet k n Z₀) :
    cMax k n Z₀ ∈ minSet k n Z₀ := maxZ_mem (minSet_nonempty hn hZ)

/-- If `X` contains `Z₀ ∩ [c_max, n - 1]`, then every global minimum representative
`r ∈ minSet k n (gen n X)` satisfies `r ≤ c_max` (no global minimum lies in `(c_max, n - 1]`). -/
theorem suffix_minSet_le (hn : 0 < n) {Z₀ : Set ℤ} (hZ : IsPeriodicSet k n Z₀) {X : Finset ℤ}
    (hX : ∀ r ∈ Z₀, cMax k n Z₀ ≤ r → r < n → r ∈ X) :
    ∀ r ∈ minSet k n (gen n X), r ≤ cMax k n Z₀ := by
  intro r hr
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨hr0, hrn⟩, hrmin⟩ := mem_minSet.1 hr
  obtain ⟨⟨hc0, hcn⟩, hcmin⟩ := mem_minSet.1 (suffix_cMax_mem hn hZ)
  have hlt : height k n Z₀ (cMax k n Z₀) < height k n Z₀ r := by
    refine lt_of_le_of_ne (hcmin r) fun heq => ?_
    have : r ∈ minSet k n Z₀ := mem_minSet.2 ⟨⟨hr0, hrn⟩, fun s => heq ▸ hcmin s⟩
    exact absurd (le_maxZ this) (not_le.2 hcon)
  have h1 := height_sub k n Z₀ hcon.le
  have h2 := height_sub k n (gen n X) hcon.le
  have h3 : count Z₀ (cMax k n Z₀) r ≤ count (gen n X) (cMax k n Z₀) r :=
    count_mono_set fun s hs1 hs2 hs => subset_gen (hX s hs hs1 (hs2.trans hrn))
  have h4 : (n : ℤ) * count Z₀ (cMax k n Z₀) r ≤ n * count (gen n X) (cMax k n Z₀) r :=
    mul_le_mul_of_nonneg_left h3 (by omega)
  have h5 := hrmin (cMax k n Z₀)
  linarith

/-- For a box vertex `X` whose `minSet` representatives all satisfy `r ≤ c_max`, the part of `X` in
`[c_max, n - 1]` does not decrease along an edge `Edge k n X Y`. -/
theorem suffix_edge_mem (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ} {X Y : Finset ℤ}
    (hbox : InBox k n X) (hmin : ∀ r ∈ minSet k n (gen n X), r ≤ cMax k n Z₀)
    (hXY : Edge k n X Y) : ∀ r ∈ X, cMax k n Z₀ ≤ r → r < n → r ∈ Y := by
  intro r hr hcr hrn
  have hn : 0 < n := hk.trans hkn
  rcases hXY with ⟨hT, z, -, -, -, rfl⟩ | ⟨hH, v, -, -, -, rfl⟩
  · have ha := hmin _ (aStar_mem_minSet hn (hbox.config.gen_periodic hn))
    have hT' : minZ X < aStar k n (gen n X) := hT
    exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨by omega, hr⟩)
  · have hmax := ((window_property_proof hk hkn hbox).2 hH).2
    exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨by omega, hr⟩)

/-- Every vertex reachable from the starting vertex lies in the box and contains
`Z₀ ∩ [c_max, n - 1]`. -/
theorem suffix_reaches (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀)
    {X : Finset ℤ} (hX : Reaches k n (startVertex n Z₀) X) :
    InBox k n X ∧ ∀ r ∈ Z₀, cMax k n Z₀ ≤ r → r < n → r ∈ X := by
  have hn : 0 < n := hk.trans hkn
  induction hX with
  | refl =>
    obtain ⟨hbox, -, -, hp, -⟩ := startVertex_head_proof hk hkn hZ
    refine ⟨hbox, fun r hr hcr hrn => ?_⟩
    have hc : (n : ℤ) - period Z₀ ≤ cMax k n Z₀ := le_maxZ (suffix_sub_period_mem_minSet hn hZ)
    exact mem_window.2 ⟨by omega, hr⟩
  | tail _ hXY ih =>
    obtain ⟨hbox, hsub⟩ := ih
    refine ⟨thm_2_3_1_proof hk hkn hbox hXY, fun r hr hcr hrn => ?_⟩
    exact suffix_edge_mem hk hkn hbox (suffix_minSet_le hn hZ.periodicSet hsub) hXY r
      (hsub r hr hcr hrn) hcr hrn

/-- Lemma 4.1 = Theorem 1.2(2)(a): every vertex reachable from `H₀` contains
`Z₀ ∩ [c_max, n - 1]`, its periodic set has no global minimum in `(c_max, n - 1]`, and the part in
`[c_max, n - 1]` does not decrease along an edge. -/
theorem lemma_4_1_proof (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀)
    {X : Finset ℤ} (hX : Reaches k n (startVertex n Z₀) X) :
    minZ X ≤ cMax k n Z₀ ∧
      (∀ r ∈ Z₀, cMax k n Z₀ ≤ r → r < n → r ∈ X) ∧
      (∀ r ∈ minSet k n (gen n X), r ≤ cMax k n Z₀) ∧
      ∀ Y, Edge k n X Y → ∀ r ∈ X, cMax k n Z₀ ≤ r → r < n → r ∈ Y := by
  have hn : 0 < n := hk.trans hkn
  obtain ⟨hbox, hsub⟩ := suffix_reaches hk hkn hZ hX
  have hc := suffix_cMax_mem hn hZ.periodicSet
  have hmin := suffix_minSet_le hn hZ.periodicSet hsub
  refine ⟨minZ_le (hsub _ (mem_of_mem_minSet hk hc) le_rfl (mem_minSet.1 hc).1.2), hsub, hmin,
    fun Y hXY => suffix_edge_mem hk hkn hbox hmin hXY⟩

/-! ## The period of reachable vertices -/

theorem suffix_minLexSet_subset {Z : Set ℤ} : minLexSet k n Z ⊆ minSet k n Z := by
  classical
  intro r hr
  unfold minLexSet at hr
  rw [Finset.mem_filter] at hr
  exact hr.1

/-- For `0 < n` and `0 < p` dividing `n`, two `IsPeriodicSet k n` sets nested on `[a, a + p)` and
each periodic with period `p` are equal. -/
theorem suffix_eq_of_period (hn : 0 < n) {Z Z' : Set ℤ} (hZ : IsPeriodicSet k n Z)
    (hZ' : IsPeriodicSet k n Z') {p : ℕ} (hp : 0 < p) (hpn : p ∣ n)
    (h : ∀ r : ℤ, r + p ∈ Z ↔ r ∈ Z) (h' : ∀ r : ℤ, r + p ∈ Z' ↔ r ∈ Z') {a : ℤ}
    (hsub : ∀ r, a ≤ r → r < a + p → r ∈ Z → r ∈ Z') : Z = Z' := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hle : a ≤ a + p := by omega
  have e1 := height_sub k n Z hle
  have e2 := height_sub k n Z' hle
  rw [hZ.height_add_period hn hpn h] at e1
  rw [hZ'.height_add_period hn hpn h'] at e2
  have hc : count Z a (a + p) = count Z' a (a + p) := mul_left_cancel₀ hn0 (by linarith)
  have hiff := eq_of_count_eq hsub hc
  have hmul : ∀ W : Set ℤ, (∀ r : ℤ, r + p ∈ W ↔ r ∈ W) → ∀ r j : ℤ, r + j * p ∈ W ↔ r ∈ W := by
    intro W hW r j
    have hper : Function.Periodic (fun r : ℤ => r ∈ W) (p : ℤ) := fun r => propext (hW r)
    exact iff_of_eq (hper.int_mul j r)
  ext r
  have hr : r = a + (r - a) % p + (r - a) / p * p := by
    have := Int.emod_add_mul_ediv (r - a) p
    rw [mul_comm] at this
    linarith
  have h1 := Int.emod_nonneg (r - a) hp0.ne'
  have h2 := Int.emod_lt_of_pos (r - a) hp0
  rw [hr, hmul Z h, hmul Z' h']
  exact hiff _ (by omega) (by omega)

/-- Proposition 4.2 = Theorem 1.2(2)(b)(i): if `c_max = n - p`, every vertex `X` reachable from
`H₀` satisfies `min X ≤ n - p`, `a*(Z_X) ≤ n - p` and `X ⊇ Z₀ ∩ [n - p, n - 1]`, and
`o(Z_X) > p` unless `Z_X = Z₀`. -/
theorem prop_4_2_proof (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀)
    (hc : cMax k n Z₀ = n - period Z₀) {X : Finset ℤ}
    (hX : Reaches k n (startVertex n Z₀) X) :
    minZ X ≤ n - period Z₀ ∧ aStar k n (gen n X) ≤ n - period Z₀ ∧
      (∀ r ∈ Z₀, (n : ℤ) - period Z₀ ≤ r → r < n → r ∈ X) ∧
      (gen n X ≠ Z₀ → period Z₀ < period (gen n X)) := by
  have hn : 0 < n := hk.trans hkn
  have hbox := (suffix_reaches hk hkn hZ hX).1
  obtain ⟨h1, h2, h3, -⟩ := lemma_4_1_proof hk hkn hZ hX
  rw [hc] at h1 h2 h3
  have hgen := hbox.config.gen_periodic hn
  refine ⟨h1, h3 _ (aStar_mem_minSet hn hgen), h2, fun hne => ?_⟩
  obtain ⟨hp, hpn, hper⟩ := hZ.periodicSet.period_spec hn
  obtain ⟨hq, hqn, hqer⟩ := hgen.period_spec hn
  obtain ⟨-, ha0, -, hset⟩ := lemma_2_2_1_minLex_proof hk hkn hgen
  have hle : period Z₀ ≤ period (gen n X) := by
    obtain ⟨m, hm⟩ := hqn
    have hdiv : n / period (gen n X) = m := Nat.div_eq_of_eq_mul_right hq hm
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hm; omega
      · exact h
    have hlast : aStar k n (gen n X) + ((m - 1 : ℕ) : ℤ) * period (gen n X) ∈
        minLexSet k n (gen n X) := by
      rw [hset, hdiv]
      exact Finset.mem_image.2 ⟨m - 1, Finset.mem_range.2 (by omega), rfl⟩
    have hle' := h3 _ (suffix_minLexSet_subset hlast)
    have hmZ : (n : ℤ) = period (gen n X) * m := by exact_mod_cast hm
    have hcast : ((m - 1 : ℕ) : ℤ) = m - 1 := by omega
    rw [hcast] at hle'
    have : (period Z₀ : ℤ) ≤ period (gen n X) := by
      linarith [sub_mul (m : ℤ) 1 (period (gen n X))]
    exact_mod_cast this
  refine lt_of_le_of_ne hle fun heq => hne ?_
  rw [← heq] at hqer
  refine (suffix_eq_of_period hn hZ.periodicSet hgen hp hpn hper hqer
    (a := (n : ℤ) - period Z₀) fun r hr1 hr2 hr => ?_).symm
  exact subset_gen (h2 r hr hr1 (by omega))

end ResidualGrassmannian
