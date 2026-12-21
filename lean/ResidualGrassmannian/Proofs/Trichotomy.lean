-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Proofs.Basic
public import ResidualGrassmannian.Proofs.MinLex
public import ResidualGrassmannian.Proofs.Suffix
public import ResidualGrassmannian.Proofs.ExtremalBlock
public import ResidualGrassmannian.Proofs.CoveredFamilies

/-!
# The trichotomy for BASE vertices in the covered families
-/

@[expose] public section

namespace ResidualGrassmannian

open Finset

variable {k n : ℕ}

/-- Every vertex reachable from the starting vertex is a configuration. -/
theorem trichotomy_config_of_reaches (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ}
    (hZ : IsShort k n Z₀) {X : Finset ℤ} (hX : Reaches k n (startVertex n Z₀) X) :
    IsConfig k n X := by
  have hbox : InBox k n X := by
    induction hX with
    | refl => exact (startVertex_head_proof hk hkn hZ).1
    | tail _ hE ih => exact thm_2_3_1_proof hk hkn ih hE
  exact hbox.config

/-- In a covered family, every vertex `X` reachable from the starting vertex `startVertex n Z₀` with
a different periodic set `gen n X ≠ Z₀` has strictly larger terminal period `period Z₀ < period (gen n X)`. -/
theorem trichotomy_period_lt (hk : 0 < k) (hkn : k < n) (hc : Covered k n) {Z₀ : Set ℤ}
    (hZ : IsShort k n Z₀) {X : Finset ℤ} (hX : Reaches k n (startVertex n Z₀) X)
    (hne : gen n X ≠ Z₀) : period Z₀ < period (gen n X) := by
  rcases lemma_5_1_proof hk hkn hc hZ with h | h
  · exact (prop_4_2_proof hk hkn hZ h hX).2.2.2 hne
  · exact (prop_4_3_proof hk hkn hZ h hX).2.2.2 hne

/-- The combinatorial core of the proof of Theorem 1.1(2): in a covered family, a BASE vertex
reachable from `H₀` is the starting diagram itself, or its periodic set has full period `n`, or it
is short of strictly larger period `q`, and then `p + q < n`. -/
theorem thm_1_1_base_trichotomy_proof (hk : 0 < k) (hkn : k < n) (hc : Covered k n) {Z₀ : Set ℤ}
    (hZ : IsShort k n Z₀) {B : Finset ℤ} (hB : Reaches k n (startVertex n Z₀) B)
    (hbase : IsBase k n B) :
    B = window n Z₀ 0 ∨ period (gen n B) = n ∨
      (period Z₀ < period (gen n B) ∧ period (gen n B) < n ∧
        period Z₀ + period (gen n B) < n) := by
  have hn : 0 < n := hk.trans hkn
  have hBc := trichotomy_config_of_reaches hk hkn hZ hB
  by_cases hgen : gen n B = Z₀
  · left
    have hmin : minZ B = 0 := by
      have hbase' : minZ B = aStar k n (gen n B) := hbase
      rw [hbase', hgen, hZ.aStar_eq]
    have hwin := (window_gen_proof hk hBc).2
    rw [hgen, hmin] at hwin
    exact hwin.symm
  · right
    have hlt := trichotomy_period_lt hk hkn hc hZ hB hgen
    obtain ⟨_, ⟨e, he⟩, _⟩ := (hBc.gen_periodic hn).period_spec hn
    -- `q` divides `n`, so `q = n` or `2 q ≤ n`
    rcases Nat.lt_or_ge e 2 with he2 | he2
    · left
      obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
      · omega
      · omega
    · right
      have h2 : period (gen n B) * 2 ≤ n := by
        calc period (gen n B) * 2 ≤ period (gen n B) * e := Nat.mul_le_mul_left _ he2
          _ = n := he.symm
      omega

end ResidualGrassmannian
