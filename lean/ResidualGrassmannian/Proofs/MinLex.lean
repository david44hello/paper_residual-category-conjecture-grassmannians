-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Proofs.Basic
public import ResidualGrassmannian.Proofs.Diagrams
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ResidualGrassmannian

open Finset

variable {k n : ℕ}

/-! ## Diagrams at two positions -/

/-- Membership in `minLexSet`. -/
theorem minlex_mem_minLexSet {Z : Set ℤ} {a : ℤ} :
    a ∈ minLexSet k n Z ↔ a ∈ minSet k n Z ∧
      ∀ b ∈ minSet k n Z, ¬ LexLT (diagramAt n Z b) (diagramAt n Z a) := by
  classical
  unfold minLexSet
  exact Finset.mem_filter

/-- Two positions have the same diagram if and only if the translates of `Z` agree. -/
theorem minlex_diagramAt_eq_iff (hn : 0 < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z) (a b : ℤ) :
    diagramAt n Z a = diagramAt n Z b ↔ ∀ r : ℤ, r + a ∈ Z ↔ r + b ∈ Z := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  constructor
  · intro h r
    have h1 : (n : ℤ) ∣ r + a - (r % n + a) := by
      rw [show r + a - (r % n + a) = r - r % n by ring]
      exact Int.dvd_self_sub_emod
    have h2 : (n : ℤ) ∣ r + b - (r % n + b) := by
      rw [show r + b - (r % n + b) = r - r % n by ring]
      exact Int.dvd_self_sub_emod
    rw [hZ.mem_iff_of_dvd h1, hZ.mem_iff_of_dvd h2]
    have hr : 0 ≤ r % n ∧ r % n < n :=
      ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩
    have h3 := Finset.ext_iff.mp h (r % n)
    rw [mem_diagramAt, mem_diagramAt] at h3
    exact ⟨fun h4 => (h3.mp ⟨hr, h4⟩).2, fun h4 => (h3.mpr ⟨hr, h4⟩).2⟩
  · intro h
    ext r
    rw [mem_diagramAt, mem_diagramAt, h r]

/-- Equal diagrams differ by a multiple of the minimal period. -/
theorem minlex_period_dvd_of_diagramAt_eq (hn : 0 < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z)
    {a b : ℤ} (h : diagramAt n Z a = diagramAt n Z b) : (period Z : ℤ) ∣ a - b := by
  apply hZ.period_dvd hn
  intro r
  have h1 := (minlex_diagramAt_eq_iff hn hZ a b).mp h (r - b)
  rw [show r - b + a = r + (a - b) by ring, show r - b + b = r by ring] at h1
  exact h1

/-- A period may be added any integer number of times. -/
theorem minlex_mem_add_mul {Z : Set ℤ} {p : ℤ} (hp : ∀ r : ℤ, r + p ∈ Z ↔ r ∈ Z) (j r : ℤ) :
    r + j * p ∈ Z ↔ r ∈ Z := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih => rw [← ih, show r + ((i : ℤ) + 1) * p = r + i * p + p by ring, hp]
  | pred i ih =>
    rw [← ih, ← hp (r + (-(i : ℤ) - 1) * p)]
    rw [show r + (-(i : ℤ) - 1) * p + p = r + -(i : ℤ) * p by ring]

/-- Positions that differ by a multiple of the minimal period have the same diagram. -/
theorem minlex_diagramAt_eq_of_dvd (hn : 0 < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z)
    {a b : ℤ} (h : (period Z : ℤ) ∣ a - b) : diagramAt n Z a = diagramAt n Z b := by
  rw [minlex_diagramAt_eq_iff hn hZ]
  intro r
  obtain ⟨j, hj⟩ := h
  rw [← minlex_mem_add_mul (hZ.period_spec hn).2.2 j (r + b),
    show r + b + j * (period Z : ℤ) = r + a by linarith [mul_comm j (period Z : ℤ)]]

/-- Positions that agree modulo `n` have the same diagram. -/
theorem minlex_diagramAt_eq_of_dvd_n (hn : 0 < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z)
    {a b : ℤ} (h : (n : ℤ) ∣ a - b) : diagramAt n Z a = diagramAt n Z b := by
  apply minlex_diagramAt_eq_of_dvd hn hZ
  exact dvd_trans (by exact_mod_cast (hZ.period_spec hn).2.1) h

/-- The height is invariant under any multiple of the minimal period. -/
theorem minlex_height_of_dvd (hn : 0 < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z)
    {a b : ℤ} (h : (period Z : ℤ) ∣ a - b) : height k n Z a = height k n Z b := by
  obtain ⟨j, hj⟩ := h
  have hs := hZ.height_add_period hn (hZ.period_spec hn).2.1 (hZ.period_spec hn).2.2
  have key : ∀ i r : ℤ, height k n Z (r + i * period Z) = height k n Z r := by
    intro i r
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih => rw [← ih, show r + ((i : ℤ) + 1) * (period Z : ℤ) =
        r + i * period Z + period Z by ring, hs]
    | pred i ih =>
      rw [← ih, ← hs (r + (-(i : ℤ) - 1) * (period Z : ℤ))]
      rw [show r + (-(i : ℤ) - 1) * (period Z : ℤ) + period Z = r + -(i : ℤ) * period Z by ring]
  rw [← key j b, show b + j * (period Z : ℤ) = a by linarith [mul_comm j (period Z : ℤ)]]

/-- `minLexSet` is one residue class modulo the minimal period, cut to `[0, n - 1]`. -/
theorem minlex_mem_iff_dvd (hn : 0 < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z) {a : ℤ} :
    a ∈ minLexSet k n Z ↔ (0 ≤ a ∧ a < n) ∧ (period Z : ℤ) ∣ a - aStar k n Z := by
  have hs := aStar_mem_minLexSet hn hZ
  constructor
  · intro ha
    have h1 := minlex_mem_minLexSet.mp ha
    refine ⟨(mem_minSet.mp h1.1).1, ?_⟩
    rcases aStar_lex hn hZ h1.1 with h2 | h2
    · exact minlex_period_dvd_of_diagramAt_eq hn hZ h2.symm
    · exact absurd h2 (h1.2 _ (aStar_mem_minSet hn hZ))
  · rintro ⟨h0, hd⟩
    have h1 := minlex_mem_minLexSet.mp hs
    rw [minlex_mem_minLexSet, mem_minSet, minlex_height_of_dvd hn hZ hd,
      minlex_diagramAt_eq_of_dvd hn hZ hd]
    exact ⟨⟨h0, (mem_minSet.mp h1.1).2⟩, h1.2⟩

/-- The distinguished minimum lies in `[0, period Z - 1]`. -/
theorem minlex_aStar_bounds (hn : 0 < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z) :
    0 ≤ aStar k n Z ∧ aStar k n Z < period Z := by
  have h1 := (mem_minSet.mp (aStar_mem_minSet hn hZ)).1
  refine ⟨h1.1, ?_⟩
  by_contra hlt
  have hp : (0 : ℤ) < period Z := by exact_mod_cast (hZ.period_spec hn).1
  have h2 : aStar k n Z - period Z ∈ minLexSet k n Z := by
    rw [minlex_mem_iff_dvd hn hZ]
    refine ⟨⟨by omega, by omega⟩, ⟨-1, by ring⟩⟩
  have h3 : aStar k n Z ≤ aStar k n Z - period Z := minZ_le h2
  omega

/-! ## Translates of periodic sets and iterates of the cyclic action -/

/-- A diagram is a configuration. -/
theorem minlex_isConfig {A : Finset ℤ} (hA : IsDiagram k n A) : IsConfig k n A := by
  refine ⟨hA.card, fun x hx y hy => ?_⟩
  have h1 := Finset.mem_Ico.mp (hA.subset hx)
  have h2 := Finset.mem_Ico.mp (hA.subset hy)
  omega

/-- On `[0, n - 1]` a diagram is the trace of its periodic set. -/
theorem minlex_mem_iff_gen {A : Finset ℤ} (hA : A ⊆ Finset.Ico 0 (n : ℤ)) {r : ℤ} :
    r ∈ A ↔ (0 ≤ r ∧ r < n) ∧ r ∈ gen n A := by
  constructor
  · intro hr
    exact ⟨Finset.mem_Ico.mp (hA hr), subset_gen hr⟩
  · rintro ⟨h0, hr⟩
    obtain ⟨x, hx, hd⟩ := mem_gen.mp hr
    have h1 := Finset.mem_Ico.mp (hA hx)
    have h2 : r - x = 0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega)
    rwa [show r = x by omega]

/-- The periodic set generated by the diagram at `a` is the translate of `Z` by `-a`. -/
theorem minlex_mem_gen_diagramAt (hn : 0 < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z) (a r : ℤ) :
    r ∈ gen n (diagramAt n Z a) ↔ r + a ∈ Z := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  rw [mem_gen]
  constructor
  · rintro ⟨x, hx, hd⟩
    rw [hZ.mem_iff_of_dvd (s := x + a) (by rwa [show r + a - (x + a) = r - x by ring])]
    exact (mem_diagramAt.mp hx).2
  · intro hr
    refine ⟨r % n, mem_diagramAt.mpr
      ⟨⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩, ?_⟩, Int.dvd_self_sub_emod⟩
    rwa [hZ.mem_iff_of_dvd (s := r + a)]
    rw [show r % n + a - (r + a) = -(r - r % n) by ring]
    exact (dvd_neg.mpr Int.dvd_self_sub_emod)

/-- Iterates of the cyclic action translate the generated periodic set. -/
theorem minlex_iterate (hk : 0 < k) (hkn : k < n) {A : Finset ℤ} (hA : IsDiagram k n A) (j : ℕ) :
    IsDiagram k n ((cyclicShift n)^[j] A) ∧
      ∀ r : ℤ, r + j ∈ gen n ((cyclicShift n)^[j] A) ↔ r ∈ gen n A := by
  induction j with
  | zero => simpa using hA
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h1 := cyclicShift_translate_proof hk hkn ih.1
    refine ⟨h1.1, fun r => ?_⟩
    rw [← ih.2 r, ← h1.2 (r + j)]
    push_cast
    rw [add_assoc]

/-- If `gen n A` is the translate of `Z` by `-a`, the iterates of the cyclic action on `A` are the
diagrams at the positions `a - j`. -/
theorem minlex_iterate_eq (hk : 0 < k) (hkn : k < n) {Z : Set ℤ} {A : Finset ℤ}
    (hA : IsDiagram k n A) {a : ℤ} (h : ∀ r : ℤ, r ∈ gen n A ↔ r + a ∈ Z) (j : ℕ) :
    (cyclicShift n)^[j] A = diagramAt n Z (a - j) := by
  obtain ⟨h1, h2⟩ := minlex_iterate hk hkn hA j
  ext r
  rw [minlex_mem_iff_gen h1.subset, mem_diagramAt]
  have h3 := h2 (r - j)
  rw [sub_add_cancel, h, show r - (j : ℤ) + a = r + (a - j) by ring] at h3
  rw [h3]

/-- An upper triangular diagram has last part `0`, so its shifted subset contains `0`. -/
theorem minlex_zero_mem (hk : 0 < k) {A : Finset ℤ} (hA : IsDiagram k n A)
    (hU : IsUpperTriangular k n A) : (0 : ℤ) ∈ A := by
  have h1 := hU ⟨k - 1, by omega⟩
  have h2 : ((n : ℤ) - k) * (k - (((⟨k - 1, by omega⟩ : Fin k) : ℕ) + 1)) = 0 := by
    have : (k : ℤ) - (((⟨k - 1, by omega⟩ : Fin k) : ℕ) + 1) = 0 := by
      simp only
      omega
    rw [this, mul_zero]
  rw [h2] at h1
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have h3 : parts k A ⟨k - 1, by omega⟩ ≤ 0 := by
    by_contra h4
    have := mul_pos hk' (not_le.mp h4)
    omega
  unfold parts at h3
  rw [dite_eq_left hA.card] at h3
  have h5 : ((Fin.rev (⟨k - 1, by omega⟩ : Fin k) : Fin k) : ℕ) = 0 := by
    rw [Fin.val_rev]
    simp only
    omega
  rw [h5] at h3
  have h6 := Finset.orderEmbOfFin_mem A hA.card (Fin.rev (⟨k - 1, by omega⟩ : Fin k))
  have h7 := Finset.mem_Ico.mp (hA.subset h6)
  have h8 : A.orderEmbOfFin hA.card (Fin.rev (⟨k - 1, by omega⟩ : Fin k)) = 0 := by
    push_cast at h3
    omega
  rwa [h8] at h6

/-- Translates of a set have the same minimal period. -/
theorem minlex_period_translate {Z Y : Set ℤ} {a : ℤ} (h : ∀ r : ℤ, r ∈ Y ↔ r + a ∈ Z) :
    period Y = period Z := by
  unfold period
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun h1 r => ?_, fun h1 r => ?_⟩
  · have h2 := h1 (r - a)
    rwa [h, h, show r - a + p + a = r + p by ring, sub_add_cancel] at h2
  · rw [h, h, show r + (p : ℤ) + a = r + a + p by ring, h1]

/-- The translate of a configuration is a configuration. -/
theorem minlex_translate_config {A : Finset ℤ} (hA : IsConfig k n A) (t : ℤ) :
    IsConfig k n (translate A t) := by
  refine ⟨?_, fun x hx y hy => ?_⟩
  · unfold translate
    rw [Finset.card_image_of_injective _ (add_left_injective t), hA.card]
  · have := hA.span _ (mem_translate.mp hx) _ (mem_translate.mp hy)
    omega

/-- The periodic set generated by a translate is the translate of the generated periodic set. -/
theorem minlex_mem_gen_translate {A : Finset ℤ} {t r : ℤ} :
    r ∈ gen n A ↔ r + t ∈ gen n (translate A t) := by
  rw [mem_gen, mem_gen]
  constructor
  · rintro ⟨x, hx, hd⟩
    exact ⟨x + t, mem_translate.mpr (by rwa [add_sub_cancel_right]),
      by rwa [show r + t - (x + t) = r - x by ring]⟩
  · rintro ⟨x, hx, hd⟩
    exact ⟨x - t, mem_translate.mp hx, by rwa [show r - (x - t) = r + t - x by ring]⟩

/-! ## Main statements -/

/-- Section 2.2: a configuration `X` generates a periodic set `gen n X` and is recovered as its
window starting at the supplied minimum `minZ X`. -/
theorem window_gen_proof {X : Finset ℤ} (hk : 0 < k) (hX : IsConfig k n X) :
    IsPeriodicSet k n (gen n X) ∧ window n (gen n X) (minZ X) = X := by
  have hn : 0 < n := by
    obtain ⟨x, hx⟩ := hX.nonempty hk
    have := hX.span x hx x hx
    omega
  refine ⟨hX.gen_periodic hn, ?_⟩
  ext r
  rw [mem_window]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact (hX.mem_iff hk h1 h2).mpr h3
  · intro hr
    exact ⟨⟨minZ_le hr, hX.lt_minZ_add hk hr⟩, subset_gen hr⟩

/-- Lemma 2.2(1), second part: the minima with lexicographically smallest diagram are
`a*(Z) + j o(Z)` for `0 ≤ j < n / o(Z)`, and `a*(Z) ∈ [0, o(Z) - 1]`. -/
theorem lemma_2_2_1_minLex_proof (hk : 0 < k) (hkn : k < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z) :
    period Z ∣ n ∧ 0 ≤ aStar k n Z ∧ aStar k n Z < period Z ∧
      minLexSet k n Z =
        (Finset.range (n / period Z)).image fun j : ℕ => aStar k n Z + (j : ℤ) * period Z := by
  have hn : 0 < n := by omega
  obtain ⟨hp, hpn, -⟩ := hZ.period_spec hn
  obtain ⟨h0, h1⟩ := minlex_aStar_bounds hn hZ
  refine ⟨hpn, h0, h1, ?_⟩
  obtain ⟨m, hm⟩ := hpn
  have hdiv : n / period Z = m := by
    rw [hm]
    exact Nat.mul_div_cancel_left m hp
  have hm' : (n : ℤ) = period Z * m := by exact_mod_cast hm
  have hp' : (0 : ℤ) < period Z := by exact_mod_cast hp
  rw [hdiv]
  ext a
  rw [minlex_mem_iff_dvd hn hZ, Finset.mem_image]
  constructor
  · rintro ⟨⟨h2, h3⟩, ⟨j, hj⟩⟩
    have hj0 : 0 ≤ j := by
      by_contra hneg
      have : (period Z : ℤ) * j ≤ period Z * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) hp'.le
      omega
    have hjm : j < m := by
      by_contra hge
      have : (period Z : ℤ) * m ≤ period Z * j :=
        mul_le_mul_of_nonneg_left (by omega) hp'.le
      omega
    refine ⟨j.toNat, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Int.toNat_of_nonneg hj0, mul_comm]
    omega
  · rintro ⟨j, hj, rfl⟩
    have hj' : (j : ℤ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.mp hj
    have h4 : (period Z : ℤ) * (j + 1) ≤ period Z * m := mul_le_mul_of_nonneg_left hj' hp'.le
    have h5 : (0 : ℤ) ≤ j * period Z := by positivity
    have h6 : (period Z : ℤ) * (j + 1) = j * period Z + period Z := by ring
    exact ⟨⟨by omega, by omega⟩, ⟨j, by ring⟩⟩

/-- Lemma 2.2(1), third part: the windows `W(Z, a*(Z))` are the translates by `0 ≤ t < o(μ)` of the
minimal upper triangular diagrams `μ`, each obtained once. -/
theorem lemma_2_2_1_generators_proof (hk : 0 < k) (hkn : k < n) :
    Set.BijOn (fun Z : Set ℤ => (diagramAt n Z (aStar k n Z), aStar k n Z))
      {Z | IsPeriodicSet k n Z}
      {q : Finset ℤ × ℤ | IsMinUpperTriangular k n q.1 ∧ 0 ≤ q.2 ∧ q.2 < period (gen n q.1)} := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · intro Z hZ
    rw [Set.mem_ofPred_eq] at hZ
    have hgen := minlex_mem_gen_diagramAt hn hZ (aStar k n Z)
    have hmin := aStar_mem_minSet hn hZ
    have hdiag := hZ.diagramAt_diagram (aStar k n Z)
    have hb := (mem_minSet.mp hmin).1
    obtain ⟨h0, h1⟩ := minlex_aStar_bounds hn hZ
    refine ⟨⟨hdiag, ?_, ?_⟩, h0, ?_⟩
    · rw [lemma_2_2_1_upper_proof hk hkn hZ (mem_of_mem_minSet hk hmin),
        Int.emod_eq_of_lt hb.1 hb.2]
      exact hmin
    · intro j
      dsimp only
      have hj := (minlex_iterate hk hkn hdiag j).1
      rw [minlex_iterate_eq hk hkn hdiag hgen j] at hj ⊢
      intro hU
      have h2 := (mem_diagramAt.mp (minlex_zero_mem hk hj hU)).2
      rw [zero_add] at h2
      have h3 := (lemma_2_2_1_upper_proof hk hkn hZ h2).mp hU
      rw [minlex_diagramAt_eq_of_dvd_n hn hZ
        (Int.dvd_self_sub_emod : (n : ℤ) ∣ aStar k n Z - j - (aStar k n Z - j) % n)]
      exact (minlex_mem_minLexSet.mp (aStar_mem_minLexSet hn hZ)).2 _ h3
    · dsimp only
      rw [minlex_period_translate hgen]
      exact h1
  · intro Z hZ Y hY h
    rw [Set.mem_ofPred_eq] at hZ hY
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    ext r
    have h3 := minlex_mem_gen_diagramAt hn hZ (aStar k n Z) (r - aStar k n Z)
    have h4 := minlex_mem_gen_diagramAt hn hY (aStar k n Y) (r - aStar k n Y)
    rw [sub_add_cancel] at h3 h4
    rw [← h3, ← h4, h1, h2]
  · rintro ⟨A, t⟩ ⟨hA, ht0, ht1⟩
    dsimp only at hA ht0 ht1
    have hZ : IsPeriodicSet k n (gen n (translate A t)) :=
      (minlex_translate_config (minlex_isConfig hA.diagram) t).gen_periodic hn
    have hgen : ∀ r : ℤ, r ∈ gen n A ↔ r + t ∈ gen n (translate A t) :=
      fun r => minlex_mem_gen_translate
    have hAt : diagramAt n (gen n (translate A t)) t = A := by
      have := minlex_iterate_eq hk hkn hA.diagram hgen 0
      simpa using this.symm
    rw [minlex_period_translate hgen] at ht1
    have hpn : (period (gen n (translate A t)) : ℤ) ≤ n := by
      exact_mod_cast Nat.le_of_dvd hn (hZ.period_spec hn).2.1
    have htZ : t ∈ gen n (translate A t) := by
      have := (hgen 0).mp (subset_gen (minlex_zero_mem hk hA.diagram hA.upper))
      rwa [zero_add] at this
    have htmin : t ∈ minSet k n (gen n (translate A t)) := by
      have h1 := (lemma_2_2_1_upper_proof hk hkn hZ htZ).mp (by rw [hAt]; exact hA.upper)
      rwa [Int.emod_eq_of_lt ht0 (by omega)] at h1
    have htlex : t ∈ minLexSet k n (gen n (translate A t)) := by
      rw [minlex_mem_minLexSet]
      refine ⟨htmin, fun b hb => ?_⟩
      have hb0 := (mem_minSet.mp hb).1
      have h1 : 0 ≤ (t - b) % n := Int.emod_nonneg _ hn'.ne'
      have h2 : (cyclicShift n)^[((t - b) % n).toNat] A =
          diagramAt n (gen n (translate A t)) b := by
        rw [minlex_iterate_eq hk hkn hA.diagram hgen]
        apply minlex_diagramAt_eq_of_dvd_n hn hZ
        rw [Int.toNat_of_nonneg h1, show t - (t - b) % n - b = t - b - (t - b) % n by ring]
        exact Int.dvd_self_sub_emod
      have h3 : IsUpperTriangular k n (diagramAt n (gen n (translate A t)) b) := by
        rw [lemma_2_2_1_upper_proof hk hkn hZ (mem_of_mem_minSet hk hb),
          Int.emod_eq_of_lt hb0.1 hb0.2]
        exact hb
      have h4 := hA.minimal ((t - b) % n).toNat
      rw [h2] at h4
      rw [hAt]
      exact h4 h3
    have hstar : aStar k n (gen n (translate A t)) = t := by
      obtain ⟨h1, h2⟩ := minlex_aStar_bounds hn hZ
      have h3 := ((minlex_mem_iff_dvd hn hZ).mp htlex).2
      have h4 := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; omega)
      omega
    refine ⟨gen n (translate A t), hZ, ?_⟩
    dsimp only
    rw [hstar, hAt]

/-- Lemma 2.2(1): for `0 < n`, there are `binom(n, k)` periodic sets (hence as many generator
indices when `0 < k < n`, via `lemma_2_2_1_generators_proof`). -/
theorem lemma_2_2_1_card_proof (hn : 0 < n) :
    {Z : Set ℤ | IsPeriodicSet k n Z}.ncard = n.choose k := by
  have h1 : (Finset.powersetCard k (Finset.Ico 0 (n : ℤ))).card = n.choose k := by
    rw [Finset.card_powersetCard, Int.card_Ico, sub_zero, Int.toNat_natCast]
  rw [← h1, ← Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr fun (A : Finset ℤ) _ => gen n A
  · intro A hA
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hA)
    exact (minlex_isConfig ⟨hc, hs⟩).gen_periodic hn
  · intro A B hA hB hAB
    have hA' := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hA)).1
    have hB' := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hB)).1
    ext r
    rw [minlex_mem_iff_gen hA', minlex_mem_iff_gen hB', hAB]
  · intro Z hZ
    rw [Set.mem_ofPred_eq] at hZ
    refine ⟨window n Z 0, ?_, hZ.gen_window hn 0⟩
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨fun r hr => ?_, (hZ.window_config 0).card⟩
    have := (mem_window.mp hr).1
    rw [Finset.mem_Ico]
    omega

end ResidualGrassmannian
