-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Proofs.Basic
public import ResidualGrassmannian.Proofs.MinLex
public import ResidualGrassmannian.Proofs.Hull
public import ResidualGrassmannian.Proofs.Residual

/-!
# The categorical reduction

Remove the residual objects of already resolved diagrams, then remove the two outer
blocks. Twist back by the negative period before using the defining triangle. Combining the
degree calculation with `ShortExtInput` (1-dimensionality / spanning) and `KapranovExceptional`
(detection) establishes `ExtVanish` from the fiber to the single remaining extra generator.
-/

@[expose] public section

namespace ResidualGrassmannian

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Finset

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C] [IsTriangulated C]
  {E : Finset ℤ → C}

variable {k n : ℕ}

theorem reduction_translate_zero (X : Finset ℤ) : translate X 0 = X := by
  ext r
  rw [mem_translate, sub_zero]

/-- The period `p` of a short diagram is positive and at most `n / 2`. -/
theorem reduction_short_period (hkn : k < n) {M : Finset ℤ} (hM : IsShortDiagram k n M) :
    0 < period (gen n M) ∧ 2 * period (gen n M) ≤ n := by
  have hn : 0 < n := by omega
  obtain ⟨hpos, ⟨m, hm⟩, -⟩ := ((minlex_isConfig hM.1.diagram).gen_periodic hn).period_spec hn
  refine ⟨hpos, ?_⟩
  have hlt := hM.2
  have h2 : 2 ≤ m := by
    by_contra hcon
    have h1 : m ≤ 1 := by omega
    have h3 := Nat.mul_le_mul_left (period (gen n M)) h1
    omega
  calc 2 * period (gen n M) = period (gen n M) * 2 := mul_comm _ _
    _ ≤ period (gen n M) * m := Nat.mul_le_mul_left _ h2
    _ = n := hm.symm

/-- A long diagram is not short. -/
theorem reduction_long_ne_short {A M : Finset ℤ} (hA : IsLong k n A) (hM : IsShortDiagram k n M) :
    A ≠ M := by
  rintro rfl
  exact absurd hA.2 hM.2.ne

theorem reduction_contained_trans {A B D : Finset ℤ} (h1 : Contained k A B)
    (h2 : Contained k B D) : Contained k A D := fun i => (h1 i).trans (h2 i)

/-! ## Vanishing between twists -/

/-- For minimal upper triangular `λ`, `μ` and `0 < s₁ - s₂ < n` one has
`Ext^•(Σ^λ U^*(s₁), Σ^μ U^*(s₂)) = 0` unless `λ = μ` and `o(λ)` divides `s₁ - s₂`. -/
theorem reduction_extVanish_twist (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    {A B : Finset ℤ} (hA : IsMinUpperTriangular k n A) (hB' : IsMinUpperTriangular k n B)
    {s₁ s₂ : ℤ} (h0 : s₂ < s₁) (h1 : s₁ - s₂ < n)
    (hne : A = B → ¬ (period (gen n A) : ℤ) ∣ s₁ - s₂) :
    ExtVanish (E (translate A s₁)) (E (translate B s₂)) := by
  obtain ⟨t, rfl⟩ : ∃ t, s₁ = s₂ + t := ⟨s₁ - s₂, by omega⟩
  rw [add_sub_cancel_left] at h1 hne
  intro r f
  by_contra hf
  obtain ⟨h2, h3, -⟩ := lemma_3_0_ext_proof hk hkn hB hA hB' (by omega) h1 f hf
  exact hne h2 h3

/-! ## Residual objects and other short diagrams -/

/-- Proposition 3.2(1): `Ext^•(Σ^μ U^*, F_ν^j) = 0` for short `ν ≠ μ`. -/
theorem prop_3_2_first_proof (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    {M N : Finset ℤ} (hM : IsShortDiagram k n M) (hN : IsShortDiagram k n N) (hne : N ≠ M)
    {j : ℤ} (hj0 : 0 ≤ j) (hj : j < period (gen n N)) {F : C}
    (hF : IsResidualObject k n E N j F) : ExtVanish (E M) F := by
  obtain ⟨Y, a, b, c, hT, hY⟩ := hF.high
  have hq := hN.2
  rw [← reduction_translate_zero M]
  refine extVanish_right_ext₃ hT (ExtVanish.shift_right ?_ _) (extVanish_hull_right ?_ hY)
  · exact reduction_extVanish_twist hk hkn hB hM.1 hN.1 (by omega) (by omega)
      fun h => absurd h.symm hne
  · rintro _ ⟨A, s, hA, rfl, hs⟩
    refine reduction_extVanish_twist hk hkn hB hM.1 hA.1 ?_ ?_
      fun h => absurd h.symm (reduction_long_ne_short hA hM)
    · rcases hs with ⟨h, -, -⟩ | ⟨-, h⟩ <;> omega
    · rcases hs with ⟨h, -, -⟩ | ⟨h, -⟩ <;> omega

/-- The part of Proposition 3.2(2) in which all twists differ by less than `n`: for distinct short
diagrams `μ` and `ν` (`ν ≠ μ`) with `p = o(μ)`, `q = o(ν)`, and `j < q` (not requiring `0 ≤ j`),
`Ext^•(Σ^μ U^*(p), F_ν^j) = 0` if `p + q - j < n`. -/
theorem reduction_second_of_lt (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    {M N : Finset ℤ} (hM : IsShortDiagram k n M) (hN : IsShortDiagram k n N) (hne : N ≠ M)
    {j : ℤ} (hj : j < period (gen n N))
    (hlt : (period (gen n M) : ℤ) + period (gen n N) - j < n) {F : C}
    (hF : IsResidualObject k n E N j F) :
    ExtVanish (E (translate M (period (gen n M)))) F := by
  obtain ⟨Y, a, b, c, hT, hY⟩ := hF.high
  refine extVanish_right_ext₃ hT (ExtVanish.shift_right ?_ _) (extVanish_hull_right ?_ hY)
  · exact reduction_extVanish_twist hk hkn hB hM.1 hN.1 (by omega) (by omega)
      fun h => absurd h.symm hne
  · rintro _ ⟨A, s, hA, rfl, hs⟩
    refine reduction_extVanish_twist hk hkn hB hM.1 hA.1 ?_ ?_
      fun h => absurd h.symm (reduction_long_ne_short hA hM)
    · rcases hs with ⟨h, -, -⟩ | ⟨-, h⟩ <;> omega
    · rcases hs with ⟨h, -, -⟩ | ⟨h, -⟩ <;> omega

/-- Proposition 3.2(2): for distinct short diagrams `μ` and `ν` (`ν ≠ μ`) with `p = o(μ)`,
`q = o(ν)`, and `0 ≤ j < q`, `Ext^•(Σ^μ U^*(p), F_ν^j) = 0` if `j ≥ 1`, or `p + q < n`, or
`ν ⊄ μ`. -/
theorem prop_3_2_second_proof (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    (hV : KapranovVanishing k n E) (hSerre : SerreInput k n E) {M N : Finset ℤ}
    (hM : IsShortDiagram k n M) (hN : IsShortDiagram k n N) (hne : N ≠ M) {j : ℤ} (hj0 : 0 ≤ j)
    (hj : j < period (gen n N))
    (hcase : 1 ≤ j ∨ period (gen n M) + period (gen n N) < n ∨ ¬ Contained k N M) {F : C}
    (hF : IsResidualObject k n E N j F) :
    ExtVanish (E (translate M (period (gen n M)))) F := by
  obtain ⟨-, hp⟩ := reduction_short_period hkn hM
  obtain ⟨-, hq⟩ := reduction_short_period hkn hN
  by_cases hlt : (period (gen n M) : ℤ) + period (gen n N) - j < n
  · exact reduction_second_of_lt hk hkn hB hM hN hne hj hlt hF
  -- now `j = 0` and `p = q = n / 2`
  have hNM : ¬ Contained k N M := by
    rcases hcase with h | h | h
    · omega
    · omega
    · exact h
  have htwist : (period (gen n M) : ℤ) = j - period (gen n N) + n := by omega
  -- the generators at twist `-q`, by Serre duality
  have hserre : ∀ A : Finset ℤ, IsDiagram k n A → ¬ Contained k A M →
      ExtVanish (E (translate M (period (gen n M)))) (E (translate A (j - period (gen n N)))) := by
    intro A hA hAM
    rw [htwist]
    exact hSerre M A _ hM.1.diagram hA (hV A M _ hA hM.1.diagram hAM)
  obtain ⟨Y, a, b, c, hT, hY⟩ := hF.high
  refine extVanish_right_ext₃ hT (ExtVanish.shift_right ?_ _) (extVanish_hull_right ?_ hY)
  · exact hserre N hN.1.diagram hNM
  · rintro _ ⟨A, s, hA, rfl, ⟨rfl, hNA, -⟩ | ⟨h1, h2⟩⟩
    · exact hserre A hA.1.diagram fun hAM => hNM (reduction_contained_trans hNA hAM)
    · exact reduction_extVanish_twist hk hkn hB hM.1 hA.1 (by omega) (by omega)
        fun h => absurd h.symm (reduction_long_ne_short hA hM)

/-- Eliminate the auxiliary twists in Proposition 3.3 using vanishing against their residual
objects. -/
theorem red_eliminate {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] (hk : 0 < k) (hkn : k < n)
    (hB : BorelWeilBottInput k n E) (hD : ShortExtInput k n E 𝕜)
    {Θ : ℤ → C ⥤ C} [∀ t, (Θ t).CommShift ℤ] (hΘ : TwistInput E Θ) {M : Finset ℤ}
    (hM : IsShortDiagram k n M) (P : Set (Finset ℤ × ℤ))
    (hP : ∀ q ∈ P, IsShortDiagram k n q.1 ∧ q.1 ≠ M ∧ ShortDiagramsProperty k n E q.1 ∧
      0 ≤ q.2 ∧ q.2 < period (gen n q.1))
    (hvan : ∀ q ∈ P, ∀ F : C, IsResidualObject k n E q.1 q.2 F →
      ExtVanish (E (translate M (period (gen n M)))) F)
    (hgen : hull (fun Y => Y = E M ∨ rectangularGenerators k n E Y ∨
      ∃ q ∈ P, Y = E (translate q.1 q.2)) (E (translate M (period (gen n M))))) :
    hull (fun Y => Y = E M ∨ rectangularGenerators k n E Y)
      (E (translate M (period (gen n M)))) := by
  let Q : ObjectProperty C := fun F => ∃ q ∈ P, IsResidualObject k n E q.1 q.2 F
  refine hull_chop_right (Q := Q) ?_ (hull_le_hull ?_ hgen) ?_
  · rintro X F hX ⟨q, hq, hF⟩
    obtain ⟨hN, hne, _, hj0, hj⟩ := hP q hq
    rcases hX with rfl | hX
    · exact prop_3_2_first_proof hk hkn hB hM hN hne hj0 hj hF
    · exact prop_3_1_residual_proof hk hkn hB hN hj0 hj hF X hX
  · rintro X (hX | hX | ⟨q, hq, rfl⟩)
    · exact subset_hull (.inl (.inl hX))
    · exact subset_hull (.inl (.inr hX))
    · obtain ⟨hN, _, hc, hj0, hj⟩ := hP q hq
      obtain ⟨F, hF⟩ := residual_object_exists_proof hk hkn hB hD hΘ hN hc hj0 hj
      refine hull_le_hull ?_ (prop_3_1_generates_proof hkn hN hj0 hj hF)
      rintro Y (rfl | hY)
      · exact subset_hull (.inr ⟨q, hq, hF⟩)
      · exact subset_hull (.inl (.inr hY))
  · rintro F ⟨q, hq, hF⟩
    exact hvan q hq F hF

private theorem red_boundary_add (A : Finset ℤ) (s t : ℤ) :
    translate (translate A s) t = translate A (s + t) := by
  ext x
  rw [mem_translate, mem_translate, mem_translate, add_comm s t, ← sub_sub]

private theorem red_boundary_pos (hn : 0 < n) {M : Finset ℤ} (hM : IsShortDiagram k n M) :
    (0 : ℤ) < period (gen n M) := by
  exact_mod_cast (basic_period_mem hn ((minlex_isConfig hM.1.diagram).gen_periodic hn)).1

/-- A positive twist difference less than a full period gives vanishing when either
diagram has full orbit. -/
private theorem red_boundary_gap (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    {A B : Finset ℤ} (hA : IsMinUpperTriangular k n A) (hD : IsMinUpperTriangular k n B)
    (hlong : period (gen n A) = n ∨ period (gen n B) = n) {s t : ℤ}
    (hpos : t < s) (hlt : s - t < n) :
    ExtVanish (E (translate A s)) (E (translate B t)) := by
  rw [show s = t + (s - t) by omega]
  intro r f
  by_contra hf
  obtain ⟨rfl, hd, -⟩ := lemma_3_0_ext_proof hk hkn hB hA hD (sub_pos.mpr hpos) hlt f hf
  rw [hlong.elim id id] at hd
  exact hlt.not_ge (Int.le_of_dvd (sub_pos.mpr hpos) hd)

/-- Remove the outer rectangular blocks and twist back by the period of the short diagram. -/
theorem red_boundary (hk : 0 < k) (hkn : k < n)
    (hB : BorelWeilBottInput k n E) (hV : KapranovVanishing k n E)
    {Θ : ℤ → C ⥤ C} [∀ t, (Θ t).CommShift ℤ] (hΘ : TwistInput E Θ) {M : Finset ℤ}
    (hM : IsShortDiagram k n M)
    (hgen : hull (fun Y => Y = E M ∨ rectangularGenerators k n E Y)
      (E (translate M (period (gen n M))))) :
    hull (fun Y => shortGenerators k n E M Y ∨ Y = E (translate M (-(period (gen n M) : ℤ))))
      (E M) := by
  let p : ℤ := period (gen n M)
  have hp : 0 < p := red_boundary_pos (hk.trans hkn) hM
  have hpn : p < n := Int.ofNat_lt.mpr hM.2
  let L : ObjectProperty C := fun Y =>
    ∃ B, IsLong k n B ∧ ¬ Contained k M B ∧ Y = E (translate B 0)
  let R : ObjectProperty C := fun Y =>
    ∃ A s, IsLong k n A ∧ p ≤ s ∧ s < n ∧ (s = p → ¬ Contained k A M) ∧
      Y = E (translate A s)
  let K : ObjectProperty C := fun Y => Y = E M ∨
    ∃ A s, IsLong k n A ∧ 0 ≤ s ∧ s ≤ p ∧ (s = 0 → Contained k M A) ∧
      (s = p → Contained k A M) ∧ Y = E (translate A s)
  have hall : hull (fun Y => (R Y ∨ K Y) ∨ L Y) (E (translate M p)) := by
    refine hull_le_hull ?_ hgen
    rintro _ (rfl | ⟨A, s, hA, hs, hsn, rfl⟩)
    · exact subset_hull (.inl (.inr (.inl rfl)))
    apply subset_hull
    by_cases h0 : s = 0 → Contained k M A
    · by_cases hsp : s ≤ p
      · by_cases h1 : s = p → Contained k A M
        · exact .inl (.inr (.inr ⟨A, s, hA, hs, hsp, h0, h1, rfl⟩))
        · obtain ⟨he, hn⟩ := not_imp.mp h1
          exact .inl (.inl ⟨A, s, hA, he.ge, hsn, fun _ => hn, rfl⟩)
      · exact .inl (.inl ⟨A, s, hA, by omega, hsn, fun he => (hsp he.le).elim, rfl⟩)
    · obtain ⟨rfl, hn⟩ := not_imp.mp h0
      exact .inr ⟨A, hA, hn, rfl⟩
  -- Remove the diagrams at twist zero which do not contain M.
  have hmid : hull (fun Y => R Y ∨ K Y) (E (translate M p)) := by
    refine hull_chop_right (Q := L) ?_ hall ?_
    · rintro _ _ hX ⟨B, hD, hn, rfl⟩
      rcases hX with ⟨A, s, hA, hs, hsn, _, rfl⟩ | (rfl | ⟨A, s, hA, hs, hsp, h0, _, rfl⟩)
      · exact red_boundary_gap hk hkn hB hA.1 hD.1 (.inl hA.2) (hp.trans_le hs) (by omega)
      · simpa only [reduction_translate_zero] using hV M B 0 hM.1.diagram hD.1.diagram hn
      · rcases hs.eq_or_lt with he | hlt
        · subst s
          exact hV A B 0 hA.1.diagram hD.1.diagram
            (fun hAB => hn fun i => (h0 rfl i).trans (hAB i))
        · exact red_boundary_gap hk hkn hB hA.1 hD.1 (.inl hA.2) hlt (by omega)
    · rintro _ ⟨B, hD, _, rfl⟩
      exact red_boundary_gap hk hkn hB hM.1 hD.1 (.inr hD.2) hp (by omega)
  -- Remove all twists above p and the diagrams at p which are not contained in M.
  have hK : hull K (E (translate M p)) := by
    refine hull_chop_left (P := R) ?_ hmid ?_
    · rintro _ _ ⟨A, s, hA, hs, hsn, hn, rfl⟩ (rfl | ⟨B, t, hD, ht, htp, _, h1, rfl⟩)
      · simpa only [reduction_translate_zero] using
          red_boundary_gap hk hkn hB hA.1 hM.1 (.inl hA.2) (hp.trans_le hs) (by omega)
      · rcases (htp.trans hs).eq_or_lt with he | hlt
        · subst t
          have he : s = p := le_antisymm htp hs
          exact hV A B s hA.1.diagram hD.1.diagram
            (fun hAB => hn he fun i => (hAB i).trans (h1 he i))
        · exact red_boundary_gap hk hkn hB hA.1 hD.1 (.inl hA.2) hlt (by omega)
    · rintro _ ⟨A, s, hA, hs, hsn, hn, rfl⟩
      rcases hs.eq_or_lt with he | hlt
      · subst s
        exact hV A M p hA.1.diagram hM.1.diagram (hn rfl)
      · exact red_boundary_gap hk hkn hB hA.1 hM.1 (.inl hA.2) hlt (by omega)
  obtain ⟨e⟩ := hΘ.obj (-p) (translate M p)
  rw [red_boundary_add, add_neg_cancel, reduction_translate_zero] at e
  refine hull_iso e (hull_map (Θ (-p)) (hΘ.triangulated _) ?_ hK)
  rintro _ (rfl | ⟨A, s, hA, hs, hsp, h0, h1, rfl⟩)
  · obtain ⟨eM⟩ := hΘ.obj (-p) M
    exact hull_iso eM.symm (subset_hull (.inr rfl))
  · obtain ⟨eA⟩ := hΘ.obj (-p) (translate A s)
    rw [red_boundary_add] at eA
    refine hull_iso eA.symm (subset_hull (.inl ⟨A, s + -p, hA, rfl, ?_⟩))
    change (s + -p = -p ∧ _) ∨ (-p < s + -p ∧ s + -p < 0) ∨ _
    rcases hs.eq_or_lt with he | hpos
    · exact .inl ⟨by omega, h0 he.symm, reduction_long_ne_short hA hM⟩
    rcases hsp.eq_or_lt with he | hlt
    · exact .inr (.inr ⟨by omega, h1 he, reduction_long_ne_short hA hM⟩)
    · exact .inr (.inl ⟨by omega, by omega⟩)

/-- The generators of the short-diagram subcategory are left orthogonal to the
short diagram twisted by the negative of its period. -/
theorem red_short_vanish (hk : 0 < k) (hkn : k < n)
    (hB : BorelWeilBottInput k n E) (hV : KapranovVanishing k n E)
    {M : Finset ℤ} (hM : IsShortDiagram k n M) :
    ∀ X, shortGenerators k n E M X → ExtVanish X (E (translate M (-(period (gen n M) : ℤ)))) := by
  rintro _ ⟨A, s, hA, rfl, hs⟩
  have hp := red_boundary_pos (hk.trans hkn) hM
  have hpn := hM.2
  rcases hs with ⟨rfl, hMA, hne⟩ | hs
  · apply hV _ _ _ hA.1.diagram hM.1.diagram
    intro hAM
    exact hne ((parts_bijOn_proof hkn).injOn hA.1.diagram hM.1.diagram
      (funext fun i => le_antisymm (hAM i) (hMA i)))
  · apply red_boundary_gap hk hkn hB hA.1 hM.1 (.inl hA.2)
    · rcases hs with h | h <;> omega
    · rcases hs with h | h <;> omega

section Fiber
omit [IsTriangulated C]

omit [HasZeroObject C] [Pretriangulated C] in
/-- Any nonzero map to a shift of an exceptional object detects morphisms from that
shift to all other shifts of the same object. No linearity of the shifts is needed. -/
private theorem red_detect {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] {X Y : C} {d t : ℤ}
    (he : IsExceptional 𝕜 Y) {φ : X ⟶ Y⟦d⟧} (hp : φ ≠ 0)
    (f : Y⟦d⟧ ⟶ Y⟦t⟧) (hf : φ ≫ f = 0) : f = 0 := by
  by_cases ht : t = d
  · subst t
    obtain ⟨c, hc⟩ := he.scalar ((shiftFunctor C d).preimage f)
    by_cases hz : c = 0
    · rw [← (shiftFunctor C d).map_preimage f, hc, hz, zero_smul, Functor.map_zero]
    have hi : f ≫ (shiftFunctor C d).map (c⁻¹ • 𝟙 Y) = 𝟙 _ := by
      rw [← (shiftFunctor C d).map_preimage f, ← Functor.map_comp, hc]
      simp [smul_smul, inv_mul_cancel₀ hz]
    exact (hp (by rw [← Category.comp_id φ, ← hi, ← Category.assoc, hf, zero_comp])).elim
  · let e : Y⟦t⟧ ≅ (Y⟦t-d⟧)⟦d⟧ := (shiftFunctorAdd' C (t-d) d t (by omega)).app Y
    have he' := he.vanish (t-d) (by omega) ((shiftFunctor C d).preimage (f ≫ e.hom))
    rw [← cancel_mono e.hom, zero_comp, ← (shiftFunctor C d).map_preimage (f ≫ e.hom), he',
      Functor.map_zero]

/-- Applying Hom into all shifts of `Y` to the defining triangle. The only
nonzero degree for `X` is generated by the given morphism. -/
theorem red_fiber_vanish {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] {K X Y : C} {d : ℤ}
    (he : IsExceptional 𝕜 Y) {i : K ⟶ X} {φ : X ⟶ Y⟦d⟧} {δ : Y⟦d⟧ ⟶ K⟦(1 : ℤ)⟧}
    (hp : φ ≠ 0) (hT : Triangle.mk i φ δ ∈ distTriang C)
    (hd : ∀ r : ℤ, r ≠ d → ∀ f : X ⟶ Y⟦r⟧, f = 0)
    (hspan : ∀ f : X ⟶ Y⟦d⟧, ∃ c : 𝕜, f = c • φ) : ExtVanish K Y := by
  intro r f
  have h₁₂ : i ≫ φ = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have h₂₃ : φ ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
  have hi (u : X ⟶ Y⟦r⟧) : i ≫ u = 0 := by
    by_cases h : r = d
    · subst r
      obtain ⟨c, rfl⟩ := hspan u
      rw [Linear.comp_smul, h₁₂, smul_zero]
    · rw [hd r h u, comp_zero]
  let e : (Y⟦r⟧)⟦(1 : ℤ)⟧ ≅ Y⟦r+1⟧ := ((shiftFunctorAdd C r (1 : ℤ)).app Y).symm
  have hδ : δ ≫ f⟦(1 : ℤ)⟧' = 0 := by
    rw [← cancel_mono e.hom, zero_comp]
    apply red_detect he hp
    rw [← Category.assoc, ← Category.assoc, h₂₃, zero_comp, zero_comp]
  obtain ⟨u, hu⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) (f⟦(1 : ℤ)⟧') hδ
  change X⟦(1 : ℤ)⟧ ⟶ (Y⟦r⟧)⟦(1 : ℤ)⟧ at u
  change f⟦(1 : ℤ)⟧' = (-i⟦(1 : ℤ)⟧') ≫ u at hu
  apply (shiftFunctor C (1 : ℤ)).map_injective
  rw [hu, Functor.map_zero, Preadditive.neg_comp, ← (shiftFunctor C (1 : ℤ)).map_preimage u,
    ← Functor.map_comp, hi, Functor.map_zero, neg_zero]

end Fiber

/-- At the negative twist the nonzero map from the given triangle spans the single
possible degree. The degree constraint follows by applying the weight calculation both
to this nonzero map and to any other nonzero class. -/
theorem red_fiber_diagram {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] (hk : 0 < k) (hkn : k < n)
    (hB : BorelWeilBottInput k n E) (hE : KapranovExceptional k n E 𝕜)
    (hD : ShortExtInput k n E 𝕜) {M : Finset ℤ} (hM : IsShortDiagram k n M)
    {K : C} {i : K ⟶ E M}
    {φ : E M ⟶ (E (translate M (-(period (gen n M) : ℤ))))⟦(extDegree k n M : ℤ)⟧}
    {δ : (E (translate M (-(period (gen n M) : ℤ))))⟦(extDegree k n M : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧}
    (hφ : φ ≠ 0) (hT : Triangle.mk i φ δ ∈ distTriang C) :
    ExtVanish K (E (translate M (-(period (gen n M) : ℤ)))) := by
  let p : ℤ := period (gen n M)
  have hn := hk.trans hkn
  have hp : 0 < p := by
    have := ((minlex_isConfig hM.1.diagram).gen_periodic hn).period_spec hn
    unfold p
    omega
  have hpn : p < n := by have := hM.2; unfold p; omega
  have hzero : translate M (-p + p) = M := by
    ext x
    rw [mem_translate]
    simp
  apply red_fiber_vanish (hE M (-p) hM.1.diagram) hφ hT
  · have degree (r : ℤ) (f : E M ⟶ (E (translate M (-p)))⟦r⟧) (hf : f ≠ 0) :
        (n : ℤ) * r = k * p * ((n : ℤ) - k) := by
      have hs := lemma_3_0_ext_proof hk hkn hB hM.1 hM.1 (s := -p) (r := r) hp hpn
      rw [hzero] at hs
      exact (hs f hf).2.2
    intro r hr f
    by_contra hf
    have heq := (degree r f hf).trans (degree _ φ hφ).symm
    exact hr (mul_left_cancel₀ (by omega : (n : ℤ) ≠ 0) heq)
  · have hs := hD M (-p) hM
    change ∃ ψ : E (translate M (-p+p)) ⟶ (E (translate M (-p)))⟦(extDegree k n M : ℤ)⟧,
      ψ ≠ 0 ∧ ∀ f, ∃ c : 𝕜, f = c • ψ at hs
    rw [hzero] at hs
    obtain ⟨ψ, _, span⟩ := hs
    obtain ⟨a, ha⟩ := span φ
    have ha0 : a ≠ 0 := fun he => hφ (by rw [ha, he, zero_smul])
    intro f
    obtain ⟨b, hb⟩ := span f
    exact ⟨b / a, by rw [ha, hb, smul_smul, div_mul_cancel₀ _ ha0]⟩

/-- After twisting back, the defining triangle itself places the fiber in the enlarged
subcategory. Its vanishing against the only extra generator removes that generator. -/
theorem red_last_chop {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] (hk : 0 < k) (hkn : k < n)
    (hB : BorelWeilBottInput k n E) (hE : KapranovExceptional k n E 𝕜)
    (hD : ShortExtInput k n E 𝕜) {M : Finset ℤ} (hM : IsShortDiagram k n M)
    (hgen : hull (fun Y => shortGenerators k n E M Y ∨ Y = E (translate M (-(period (gen n M) : ℤ))))
      (E M))
    (hvan : ∀ X, shortGenerators k n E M X → ExtVanish X (E (translate M (-(period (gen n M) : ℤ))))) :
    ShortDiagramsProperty k n E M := by
  intro K i φ δ hφ hT
  let Q : ObjectProperty C := fun Y => Y = E (translate M (-(period (gen n M) : ℤ)))
  refine hull_chop_right (Q := Q) (fun X Y hx hy => ?_) (hull_ext₁ hT hgen ?_) (fun Y hy => ?_)
  · change Y = _ at hy
    subst Y
    exact hvan X hx
  · exact hull_shift (subset_hull (.inr rfl)) _
  · change Y = _ at hy
    subst Y
    exact red_fiber_diagram hk hkn hB hE hD hM hφ hT

/-- The categorical reduction without Serre duality: the pairs `(ν, j) ∈ P` satisfy `j ≥ 1` or
`o(μ) + o(ν) < n`. -/
theorem reduction_core {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] (hk : 0 < k) (hkn : k < n)
    (hB : BorelWeilBottInput k n E) (hV : KapranovVanishing k n E)
    (hE : KapranovExceptional k n E 𝕜) (hD : ShortExtInput k n E 𝕜)
    {Θ : ℤ → C ⥤ C} [∀ t, (Θ t).CommShift ℤ] (hΘ : TwistInput E Θ) {M : Finset ℤ}
    (hM : IsShortDiagram k n M) (P : Set (Finset ℤ × ℤ))
    (hP : ∀ q ∈ P, IsShortDiagram k n q.1 ∧ q.1 ≠ M ∧ ShortDiagramsProperty k n E q.1 ∧
      0 ≤ q.2 ∧ q.2 < period (gen n q.1) ∧
      (1 ≤ q.2 ∨ period (gen n M) + period (gen n q.1) < n))
    (hgen : hull (fun Y => Y = E M ∨ rectangularGenerators k n E Y ∨
      ∃ q ∈ P, Y = E (translate q.1 q.2)) (E (translate M (period (gen n M))))) :
    ShortDiagramsProperty k n E M := by
  refine red_last_chop hk hkn hB hE hD hM (red_boundary hk hkn hB hV hΘ hM
    (red_eliminate hk hkn hB hD hΘ hM P (fun q hq => ?_) (fun q hq F hF => ?_) hgen))
    (red_short_vanish hk hkn hB hV hM)
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := hP q hq
    exact ⟨h1, h2, h3, h4, h5⟩
  · obtain ⟨h1, h2, -, h4, h5, h6⟩ := hP q hq
    obtain ⟨-, hp⟩ := reduction_short_period hkn hM
    obtain ⟨-, hq'⟩ := reduction_short_period hkn h1
    exact reduction_second_of_lt hk hkn hB hM h1 h2 h5 (by omega) hF

/-- Theorem 1.2(1) = Proposition 3.3, the categorical reduction: let `P` be a set of pairs `(ν, j)`
with `ν ≠ μ` short and already satisfying the Short Diagrams Conjecture, `0 ≤ j < o(ν)`, and
`j ≥ 1`, or `o(μ) + o(ν) < n`, or `ν ⊄ μ`. If `Σ^μ U^*(o(μ))` is generated by `Σ^μ U^*`, `ℜ` and the
`Σ^ν U^*(j)` with `(ν, j) ∈ P`, then the conjecture holds for `μ`. -/
theorem thm_1_2_1_proof {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] (hk : 0 < k) (hkn : k < n)
    (hB : BorelWeilBottInput k n E) (hV : KapranovVanishing k n E)
    (hE : KapranovExceptional k n E 𝕜) (hD : ShortExtInput k n E 𝕜) (hSerre : SerreInput k n E)
    {Θ : ℤ → C ⥤ C} [∀ t, (Θ t).CommShift ℤ] (hΘ : TwistInput E Θ) {M : Finset ℤ}
    (hM : IsShortDiagram k n M) (P : Set (Finset ℤ × ℤ))
    (hP : ∀ q ∈ P, IsShortDiagram k n q.1 ∧ q.1 ≠ M ∧ ShortDiagramsProperty k n E q.1 ∧
      0 ≤ q.2 ∧ q.2 < period (gen n q.1) ∧
      (1 ≤ q.2 ∨ period (gen n M) + period (gen n q.1) < n ∨ ¬ Contained k q.1 M))
    (hgen : hull (fun Y => Y = E M ∨ rectangularGenerators k n E Y ∨
      ∃ q ∈ P, Y = E (translate q.1 q.2)) (E (translate M (period (gen n M))))) :
    ShortDiagramsProperty k n E M := by
  refine red_last_chop hk hkn hB hE hD hM (red_boundary hk hkn hB hV hΘ hM
    (red_eliminate hk hkn hB hD hΘ hM P (fun q hq => ?_) (fun q hq F hF => ?_) hgen))
    (red_short_vanish hk hkn hB hV hM)
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := hP q hq
    exact ⟨h1, h2, h3, h4, h5⟩
  · obtain ⟨h1, h2, -, h4, h5, h6⟩ := hP q hq
    exact prop_3_2_second_proof hk hkn hB hV hSerre hM h1 h2 h4 h5 h6 hF

end ResidualGrassmannian
