-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Defs.InvariantSets
public import ResidualGrassmannian.Proofs.Suffix
public import ResidualGrassmannian.Proofs.ExtremalBlock

@[expose] public section

namespace ResidualGrassmannian

open Finset

variable {k n : ℕ}

/-- Lemma 4.1 in full: `H₀ ∈ 𝒥(Z₀)`; for every `X ∈ 𝒥(Z₀)` the height of `Z_X` on `(c_max, n - 1]` is
larger than at `c_max`, so `M(Z_X)` does not meet `(c_max, n - 1]` and `a*(Z_X) ≤ c_max`; and `𝒥(Z₀)`
is closed under edges, along which the part in `[c_max, n - 1]` does not decrease. -/
theorem lemma_4_1_invariant_proof (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀) :
    startVertex n Z₀ ∈ suffixSet k n Z₀ ∧ ∀ X ∈ suffixSet k n Z₀,
      (∀ r, cMax k n Z₀ < r → r < n →
        height k n (gen n X) (cMax k n Z₀) < height k n (gen n X) r) ∧
      (∀ r ∈ minSet k n (gen n X), r ≤ cMax k n Z₀) ∧
      aStar k n (gen n X) ≤ cMax k n Z₀ ∧
      ∀ Y, Edge k n X Y → Y ∈ suffixSet k n Z₀ ∧
        ∀ r ∈ X, cMax k n Z₀ ≤ r → r < n → r ∈ Y := by
  have hn : 0 < n := hk.trans hkn
  have hcmem := suffix_cMax_mem hn hZ.periodicSet
  have hcZ : cMax k n Z₀ ∈ Z₀ := mem_of_mem_minSet hk hcmem
  obtain ⟨⟨hc0, hcn⟩, hcmin⟩ := mem_minSet.1 hcmem
  refine ⟨?_, ?_⟩
  · obtain ⟨hbox, hsub⟩ := suffix_reaches hk hkn hZ Relation.ReflTransGen.refl
    exact ⟨hbox, minZ_le (hsub _ hcZ le_rfl hcn), hsub⟩
  · rintro X ⟨hbox, -, hsub⟩
    have hmin := suffix_minSet_le hn hZ.periodicSet hsub
    refine ⟨fun r hcr hrn => ?_, hmin, hmin _ (aStar_mem_minSet hn (hbox.config.gen_periodic hn)),
      fun Y hXY => ?_⟩
    · have h0 : height k n Z₀ (cMax k n Z₀) < height k n Z₀ r := by
        refine lt_of_le_of_ne (hcmin r) fun heq => ?_
        have hrmem : r ∈ minSet k n Z₀ :=
          mem_minSet.2 ⟨⟨by omega, hrn⟩, fun s => heq ▸ hcmin s⟩
        have := le_maxZ hrmem
        unfold cMax at hcr
        omega
      have h1 := height_sub k n Z₀ hcr.le
      have h2 := height_sub k n (gen n X) hcr.le
      have h3 : count Z₀ (cMax k n Z₀) r ≤ count (gen n X) (cMax k n Z₀) r :=
        count_mono_set fun s hs1 hs2 hs => subset_gen (hsub s hs hs1 (hs2.trans hrn))
      have h4 := mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg n)
      linarith
    · have hmono := suffix_edge_mem hk hkn hbox hmin hXY
      have hsubY : ∀ r ∈ Z₀, cMax k n Z₀ ≤ r → r < n → r ∈ Y := fun r hr h1 h2 =>
        hmono r (hsub r hr h1 h2) h1 h2
      exact ⟨⟨thm_2_3_1_proof hk hkn hbox hXY, minZ_le (hsubY _ hcZ le_rfl hcn), hsubY⟩, hmono⟩

/-- Proposition 4.3 in full, under the extremal-block hypothesis: `H₀ ∈ 𝒥_p(Z₀)`, and for every
`X ∈ 𝒥_p(Z₀)` one has `a*(Z_X) ≤ n - p`, every edge from `X` stays in `𝒥_p(Z₀)`, and `o(Z_X) > p`
unless `Z_X = Z₀`. -/
theorem prop_4_3_invariant_proof (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀)
    (hb : ExtremalBlock k n Z₀) :
    startVertex n Z₀ ∈ blockSet k n Z₀ ∧ ∀ X ∈ blockSet k n Z₀,
      aStar k n (gen n X) ≤ n - period Z₀ ∧
      (∀ Y, Edge k n X Y → Y ∈ blockSet k n Z₀) ∧
      (gen n X ≠ Z₀ → period Z₀ < period (gen n X)) := by
  have hn : 0 < n := hk.trans hkn
  obtain ⟨m, κ, r, h⟩ := extremalblock_data hk hkn hZ.periodicSet hb
  have hbase := suffix_sub_period_mem_minSet hn hZ
  have hbZ : (n : ℤ) - period Z₀ ∈ Z₀ := mem_of_mem_minSet hk hbase
  obtain ⟨⟨hb0, hbn⟩, -⟩ := mem_minSet.1 hbase
  refine ⟨?_, ?_⟩
  · obtain ⟨hbox, hsub⟩ := extremalblock_reaches hk hkn hZ hb Relation.ReflTransGen.refl
    exact ⟨hbox, minZ_le (hsub _ hbZ le_rfl hbn), hsub⟩
  · rintro X ⟨hbox, -, hsub⟩
    have hper := hbox.config.gen_periodic hn
    have hsubG : ∀ s ∈ Z₀, (n : ℤ) - period Z₀ ≤ s → s < n → s ∈ gen n X := fun s hs h1 h2 =>
      subset_gen (hsub s hs h1 h2)
    have ha := h.aStar_le hper hsubG
    refine ⟨ha, fun Y hXY => ?_, fun hne => ?_⟩
    · have hmono : ∀ s ∈ X, (n : ℤ) - period Z₀ ≤ s → s < n → s ∈ Y := by
        intro s hs h1 h2
        rcases hXY with ⟨hT, z, -, -, -, rfl⟩ | ⟨hH, v, -, -, -, rfl⟩
        · have hT' : minZ X < aStar k n (gen n X) := hT
          exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨by omega, hs⟩)
        · have hmax := ((window_property_proof hk hkn hbox).2 hH).2
          exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨by omega, hs⟩)
      have hsubY : ∀ s ∈ Z₀, (n : ℤ) - period Z₀ ≤ s → s < n → s ∈ Y := fun s hs h1 h2 =>
        hmono s (hsub s hs h1 h2) h1 h2
      exact ⟨thm_2_3_1_proof hk hkn hbox hXY, minZ_le (hsubY _ hbZ le_rfl hbn), hsubY⟩
    · by_contra hcon
      exact hne (h.eq_of_period_le hper hsubG (not_lt.1 hcon))

end ResidualGrassmannian
