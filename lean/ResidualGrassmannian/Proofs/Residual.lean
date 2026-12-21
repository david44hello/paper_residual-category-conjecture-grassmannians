-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Proofs.Basic
public import ResidualGrassmannian.Proofs.Diagrams
public import ResidualGrassmannian.Proofs.MinLex
public import ResidualGrassmannian.Proofs.Weights
public import ResidualGrassmannian.Proofs.Hull

/-!
# The residual objects of the short diagrams

Given a `𝕜`-linear triangulated category, a short diagram `ν` satisfying `ShortDiagramsProperty`,
`0 ≤ j < o(ν)`, and the explicit inputs `BorelWeilBottInput`, `ShortExtInput`, and `TwistInput`,
an object `F_ν^j` satisfying `IsResidualObject` is constructed as a cone, and an octahedron gives
its second distinguished triangle (`residual_object_exists`). At valid short-diagram indices
(`IsShortDiagram k n N`, `0 ≤ j < o(ν)`) and for any object(s) satisfying `IsResidualObject`:
`BorelWeilBottInput` yields membership in `residualCategory` and (for distinct index pairs
`(N₁, j₁) ≠ (N₂, j₂)`) complete orthogonality in both orders; adding `KapranovVanishing` and
`KapranovExceptional` (over a `𝕜`-linear category) yields exceptionality; and for `k < n` the low
triangle alone (with no named external input) yields generation of `E (translate N j)` together
with `rectangularGenerators`.
-/

@[expose] public section

namespace ResidualGrassmannian

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Finset

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C] [IsTriangulated C]
  {E : Finset ℤ → C}

variable {k n : ℕ}

/-- Lemma 3.0: for minimal upper triangular `λ`, `μ` and `0 < t < n`, a nonzero class in
`Ext^r(Σ^λ U^*(s + t), Σ^μ U^*(s))` forces `λ = μ`, `o(λ) ∣ t` and `n * r = k * t * (n - k)`. -/
theorem lemma_3_0_ext_proof (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    {L M : Finset ℤ} (hL : IsMinUpperTriangular k n L) (hM : IsMinUpperTriangular k n M)
    {s t r : ℤ} (ht0 : 0 < t) (htn : t < n)
    (f : E (translate L (s + t)) ⟶ (E (translate M s))⟦r⟧) (hf : f ≠ 0) :
    L = M ∧ (period (gen n L) : ℤ) ∣ t ∧ (n : ℤ) * r = k * t * ((n : ℤ) - k) := by
  obtain ⟨β, hβ⟩ := hB L M s t r hL.diagram hM.diagram ht0 htn f hf
  exact lemma_3_0_proof hk hkn hL hM ht0 htn hβ

/-! ## Translates and inclusions of diagrams -/

theorem residual_translate_zero (X : Finset ℤ) : translate X 0 = X := by
  ext r
  rw [mem_translate, sub_zero]

theorem residual_translate_translate (X : Finset ℤ) (a b : ℤ) :
    translate (translate X a) b = translate X (a + b) := by
  ext r
  rw [mem_translate, mem_translate, mem_translate, show r - b - a = r - (a + b) by ring]

/-- Two diagrams contained in each other are equal. -/
theorem residual_contained_antisymm {A B : Finset ℤ} (hA : IsDiagram k n A) (hB : IsDiagram k n B)
    (h₁ : Contained k A B) (h₂ : Contained k B A) : A = B :=
  diagrams_parts_injective hA.card hB.card (funext fun i => le_antisymm (h₁ i) (h₂ i))

/-! ## Vanishing between twists that differ by less than `n` -/

/-- The graded Hom space from `Σ^λ U^*(s₁)` to `Σ^μ U^*(s₂)`, `0 < s₁ - s₂ < n`, vanishes unless
`λ = μ` and `o(λ)` divides `s₁ - s₂`. -/
theorem residual_extVanish (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    {L M : Finset ℤ} (hL : IsMinUpperTriangular k n L) (hM : IsMinUpperTriangular k n M)
    {s₁ s₂ : ℤ} (h0 : 0 < s₁ - s₂) (h1 : s₁ - s₂ < n)
    (hne : ¬ (L = M ∧ (period (gen n L) : ℤ) ∣ s₁ - s₂)) :
    ExtVanish (E (translate L s₁)) (E (translate M s₂)) := by
  intro r f
  by_contra hf
  have key : ∀ u : ℤ, u = s₂ + (s₁ - s₂) →
      ∀ g : E (translate L u) ⟶ (E (translate M s₂))⟦r⟧, g ≠ 0 → False := by
    rintro _ rfl g hg
    have h := lemma_3_0_ext_proof hk hkn hB hL hM h0 h1 g hg
    exact hne ⟨h.1, h.2.1⟩
  exact key s₁ (by ring) f hf

/-- The vanishing when the first diagram is long. -/
theorem residual_extVanish_long_left (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    {L M : Finset ℤ} (hL : IsLong k n L) (hM : IsMinUpperTriangular k n M)
    {s₁ s₂ : ℤ} (h0 : 0 < s₁ - s₂) (h1 : s₁ - s₂ < n) :
    ExtVanish (E (translate L s₁)) (E (translate M s₂)) := by
  refine residual_extVanish hk hkn hB hL.1 hM h0 h1 ?_
  rintro ⟨-, hd⟩
  rw [hL.2] at hd
  have := Int.le_of_dvd h0 hd
  omega

/-- The vanishing when the second diagram is long. -/
theorem residual_extVanish_long_right (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    {L M : Finset ℤ} (hL : IsMinUpperTriangular k n L) (hM : IsLong k n M)
    {s₁ s₂ : ℤ} (h0 : 0 < s₁ - s₂) (h1 : s₁ - s₂ < n) :
    ExtVanish (E (translate L s₁)) (E (translate M s₂)) := by
  refine residual_extVanish hk hkn hB hL hM.1 h0 h1 ?_
  rintro ⟨rfl, hd⟩
  rw [hM.2] at hd
  have := Int.le_of_dvd h0 hd
  omega

/-! ## Distinguished triangles -/

omit [IsTriangulated C] in
/-- Replace the first vertex of a distinguished triangle by an isomorphic object. -/
theorem residual_triangle_iso₁ {T : Triangle C} (hT : T ∈ distTriang C) {X : C} (e : T.obj₁ ≅ X) :
    Triangle.mk (e.inv ≫ T.mor₁) T.mor₂ (T.mor₃ ≫ e.hom⟦(1 : ℤ)⟧') ∈ distTriang C := by
  refine isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ e.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · simp
  · simp
  · simp [← Functor.map_comp]

omit [IsTriangulated C] in
/-- Replace the second vertex of a distinguished triangle by an isomorphic object. -/
theorem residual_triangle_iso₂ {T : Triangle C} (hT : T ∈ distTriang C) {X : C} (e : T.obj₂ ≅ X) :
    Triangle.mk (T.mor₁ ≫ e.hom) (e.inv ≫ T.mor₂) T.mor₃ ∈ distTriang C := by
  refine isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_)
  · simp
  · simp
  · simp

omit [IsTriangulated C] in
/-- If `Ext^•(X, T₁) = 0` for a distinguished triangle `T₁ ⟶ T₂ ⟶ T₃ ⟶ T₁[1]`, then every
morphism `X ⟶ T₃[r]` factors through `T₂[r]`. -/
theorem residual_factor {T : Triangle C} (hT : T ∈ distTriang C) {X : C}
    (hX : ExtVanish X T.obj₁) (r : ℤ) (g : X ⟶ T.obj₃⟦r⟧) :
    ∃ g' : X ⟶ T.obj₂⟦r⟧, g = g' ≫ T.mor₂⟦r⟧' := by
  obtain ⟨u, hu⟩ : ∃ u : X ⟶ T.obj₂⟦r⟧, g = u ≫ (r.negOnePow • T.mor₂⟦r⟧') :=
    Triangle.coyoneda_exact₃ _ (Triangle.shift_distinguished T hT r) g
      (((hX.shift_right r).shift_right 1).hom_eq_zero _)
  refine ⟨r.negOnePow • u, ?_⟩
  rw [hu, Linear.comp_units_smul, Linear.units_smul_comp]

/-! ## The generators -/

omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive]
  [Pretriangulated C] [IsTriangulated C] in
/-- For `0 ≤ j < n`, every `lowGenerators` object has twist in `[0, j]` and hence belongs to the
rectangular part `rectangularGenerators`. -/
theorem residual_low_le {N : Finset ℤ} {j : ℤ} (hj0 : 0 ≤ j) (hj : j < n) {Y : C}
    (hY : lowGenerators k n E N j Y) : rectangularGenerators k n E Y := by
  obtain ⟨A, s, hA, rfl, h⟩ := hY
  refine ⟨A, s, hA, ?_, ?_, rfl⟩ <;> omega

/-- Section 3.1: if the Short Diagrams Conjecture holds for `ν`, then for every `0 ≤ j < o(ν)` there
is an object `F_ν^j` in the two triangles (3.1) and (3.2). -/
theorem residual_object_exists_proof {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] (hk : 0 < k) (hkn : k < n)
    (hB : BorelWeilBottInput k n E) (hD : ShortExtInput k n E 𝕜) {Θ : ℤ → C ⥤ C}
    [∀ t, (Θ t).CommShift ℤ] (hΘ : TwistInput E Θ) {N : Finset ℤ} (hN : IsShortDiagram k n N)
    (hc : ShortDiagramsProperty k n E N) {j : ℤ} (hj0 : 0 ≤ j) (hj : j < period (gen n N)) :
    ∃ F : C, IsResidualObject k n E N j F := by
  have hqn : (period (gen n N) : ℤ) < n := by exact_mod_cast hN.2
  -- the nonzero class and its cocone
  obtain ⟨φ, hφ⟩ : ∃ φ : E N ⟶
      (E (translate N (-(period (gen n N) : ℤ))))⟦(extDegree k n N : ℤ)⟧, φ ≠ 0 := by
    obtain ⟨φ, hφ, -⟩ := hD N (-(period (gen n N) : ℤ)) hN
    have h : ∃ φ : E (translate N (-(period (gen n N) : ℤ) + period (gen n N))) ⟶
      (E (translate N (-(period (gen n N) : ℤ))))⟦(extDegree k n N : ℤ)⟧, φ ≠ 0 := ⟨φ, hφ⟩
    rwa [neg_add_cancel, residual_translate_zero] at h
  obtain ⟨K, i, δ, hT⟩ := distinguished_cocone_triangle₁ φ
  have hK := hc K i φ δ hφ hT
  -- split the generators at the twist `-j`
  obtain ⟨K₁, K₂, f, g, δ', hT', hK₁, hK₂⟩ := hull_decomposition
    (P := fun Y : C => ∃ (A : Finset ℤ) (s : ℤ), IsLong k n A ∧ Y = E (translate A s) ∧
      ((-j ≤ s ∧ s < 0) ∨ (s = 0 ∧ Contained k A N ∧ A ≠ N)))
    (Q := fun Y : C => ∃ (A : Finset ℤ) (s : ℤ), IsLong k n A ∧ Y = E (translate A s) ∧
      ((s = -(period (gen n N) : ℤ) ∧ Contained k N A ∧ A ≠ N) ∨
        (-(period (gen n N) : ℤ) < s ∧ s < -j)))
    (X := K)
    (by
      rintro _ _ ⟨A, s, hA, rfl, hs⟩ ⟨B, t, hB', rfl, ht⟩
      exact residual_extVanish_long_left hk hkn hB hA hB'.1 (by omega) (by omega))
    (hull_le_hull (fun X hX => by
      obtain ⟨A, s, hA, rfl, hs⟩ := hX
      apply subset_hull
      rcases hs with hs | hs | hs
      · exact Or.inr ⟨A, s, hA, rfl, Or.inl hs⟩
      · by_cases hsj : -j ≤ s
        · exact Or.inl ⟨A, s, hA, rfl, Or.inl ⟨hsj, hs.2⟩⟩
        · exact Or.inr ⟨A, s, hA, rfl, Or.inr ⟨hs.1, by omega⟩⟩
      · exact Or.inl ⟨A, s, hA, rfl, Or.inr hs⟩) hK)
  -- apply the twist by `j`
  have hΘj : (Θ j).IsTriangulated := hΘ.triangulated j
  obtain ⟨e₀⟩ := hΘ.obj j N
  obtain ⟨e₁⟩ : Nonempty ((Θ j).obj (E (translate N (-(period (gen n N) : ℤ)))) ≅
      E (translate N (j - period (gen n N)))) := by
    have h := hΘ.obj j (translate N (-(period (gen n N) : ℤ)))
    rwa [residual_translate_translate, neg_add_eq_sub] at h
  have h₁₂ := (Θ j).map_distinguished _ hT'
  have h₂₃ := residual_triangle_iso₂ ((Θ j).map_distinguished _ hT) e₀
  obtain ⟨F, b, c, h₁₃⟩ :=
    distinguished_cocone_triangle ((Θ j).map f ≫ (Θ j).map i ≫ e₀.hom)
  have o := Triangulated.someOctahedron rfl h₁₂ h₂₃ h₁₃
  refine ⟨F, ⟨(Θ j).obj K₁, _, b, c, h₁₃, ?_⟩, ?_⟩
  · refine hull_map (Θ j) hΘj ?_ hK₁
    rintro _ ⟨A, s, hA, rfl, hs⟩
    obtain ⟨e⟩ := hΘ.obj j (translate A s)
    rw [residual_translate_translate] at e
    refine hull_iso e.symm (subset_hull ⟨A, s + j, hA, rfl, ?_⟩)
    rcases hs with hs | hs
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, hs.2⟩
  · let e₂ : ((Θ j).obj ((E (translate N (-(period (gen n N) : ℤ))))⟦(extDegree k n N : ℤ)⟧))⟦
        (-1 : ℤ)⟧ ≅ (E (translate N (j - period (gen n N))))⟦(extDegree k n N : ℤ) - 1⟧ :=
      (shiftFunctor C (-1 : ℤ)).mapIso (((Θ j).commShiftIso (extDegree k n N : ℤ)).app _ ≪≫
        (shiftFunctor C (extDegree k n N : ℤ)).mapIso e₁) ≪≫
        ((shiftFunctorAdd' C (extDegree k n N : ℤ) (-1) ((extDegree k n N : ℤ) - 1)
          (by ring)).app _).symm
    refine ⟨(Θ j).obj K₂, _, _, _,
      residual_triangle_iso₁ (inv_rot_of_distTriang _ o.mem) e₂, ?_⟩
    refine hull_map (Θ j) hΘj ?_ hK₂
    rintro _ ⟨A, s, hA, rfl, hs⟩
    obtain ⟨e⟩ := hΘ.obj j (translate A s)
    rw [residual_translate_translate] at e
    refine hull_iso e.symm (subset_hull ⟨A, s + j, hA, rfl, ?_⟩)
    rcases hs with hs | hs
    · exact Or.inl ⟨by omega, hs.2⟩
    · exact Or.inr (by omega)

/-- Proposition 3.1(1): the objects `F_ν^j` lie in the residual category. -/
theorem prop_3_1_residual_proof (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    {N : Finset ℤ} (hN : IsShortDiagram k n N) {j : ℤ} (hj0 : 0 ≤ j)
    (hj : j < period (gen n N)) {F : C} (hF : IsResidualObject k n E N j F) :
    residualCategory k n E F := by
  have hqn : (period (gen n N) : ℤ) < n := by exact_mod_cast hN.2
  rintro _ ⟨A, s, hA, hs0, hsn, rfl⟩
  by_cases hsj : s ≤ j
  · obtain ⟨Y, a, b, c, hT, hY⟩ := hF.high
    refine extVanish_right_ext₃ hT ?_ ?_
    · exact (residual_extVanish_long_left hk hkn hB hA hN.1 (by omega) (by omega)).shift_right _
    · refine extVanish_hull_right ?_ hY
      rintro _ ⟨B, t, hB', rfl, ht⟩
      exact residual_extVanish_long_left hk hkn hB hA hB'.1 (by omega) (by omega)
  · obtain ⟨Y, a, b, c, hT, hY⟩ := hF.low
    refine extVanish_right_ext₃ hT ?_ ?_
    · refine extVanish_hull_right ?_ hY
      rintro _ ⟨B, t, hB', rfl, ht⟩
      exact residual_extVanish_long_left hk hkn hB hA hB'.1 (by omega) (by omega)
    · exact residual_extVanish_long_left hk hkn hB hA hN.1 (by omega) (by omega)

/-- Proposition 3.1(2), first part: the objects `F_ν^j` are exceptional. -/
theorem prop_3_1_exceptional_proof {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] (hk : 0 < k) (hkn : k < n)
    (hB : BorelWeilBottInput k n E) (hV : KapranovVanishing k n E)
    (hE : KapranovExceptional k n E 𝕜) {N : Finset ℤ} (hN : IsShortDiagram k n N) {j : ℤ}
    (hj0 : 0 ≤ j) (hj : j < period (gen n N)) {F : C} (hF : IsResidualObject k n E N j F) :
    IsExceptional 𝕜 F := by
  have hqn : (period (gen n N) : ℤ) < n := by exact_mod_cast hN.2
  have hres := prop_3_1_residual_proof hk hkn hB hN hj0 hj hF
  have hEN := hE N j hN.1.diagram
  obtain ⟨Y, a, b, c, hT, hY⟩ := hF.low
  have hYF : ExtVanish Y F := extVanish_hull_left
    (fun X hX => hres X (residual_low_le hj0 (by omega) hX)) hY
  have hNY : ExtVanish (E (translate N j)) Y := by
    refine extVanish_hull_right ?_ hY
    rintro _ ⟨A, s, hA, rfl, hs | ⟨rfl, hAN, hne⟩⟩
    · exact residual_extVanish_long_right hk hkn hB hN.1 hA (by omega) (by omega)
    · exact hV N A s hN.1.diagram hA.1.diagram fun hNA =>
        hne (residual_contained_antisymm hA.1.diagram hN.1.diagram hAN hNA)
  -- a morphism out of `F` that vanishes on `Σ^ν U^*(j)` factors through `Y[1]`
  have hzero : ∀ (r : ℤ) (f : F ⟶ F⟦r⟧), b ≫ f = 0 → f = 0 := by
    intro r f hf
    obtain ⟨h, hh⟩ := Triangle.yoneda_exact₃ _ hT f hf
    rw [hh, hYF.shift_left 1 r h, comp_zero]
  have hzero' : ∀ f : F ⟶ F, b ≫ f = 0 → f = 0 := by
    intro f hf
    obtain ⟨h, hh⟩ := Triangle.yoneda_exact₃ _ hT f hf
    rw [hh, (hYF.shift_left 1).hom_eq_zero h, comp_zero]
  refine ⟨fun hF0 => ?_, fun r hr f => hzero r f ?_, fun f => ?_⟩
  · refine hEN.ne_zero (isZero_of_extVanish_self (extVanish_right_ext₂ hT hNY ?_))
    intro r f
    exact ((shiftFunctor C r).map_isZero hF0).eq_of_tgt _ _
  · obtain ⟨g, hg⟩ := residual_factor hT hNY r (b ≫ f)
    rw [hg, hEN.vanish r hr g, zero_comp]
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hT (b ≫ f)
      ((hNY.shift_right 1).hom_eq_zero _)
    obtain ⟨x, hx⟩ := hEN.scalar g
    refine ⟨x, sub_eq_zero.1 (hzero' _ ?_)⟩
    rw [Preadditive.comp_sub, hg, hx]
    simp

/-- Proposition 3.1(2), second part: the objects `F_ν^j` are completely orthogonal. -/
theorem prop_3_1_orthogonal_proof (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    {N₁ N₂ : Finset ℤ} (hN₁ : IsShortDiagram k n N₁) (hN₂ : IsShortDiagram k n N₂) {j₁ j₂ : ℤ}
    (h₁0 : 0 ≤ j₁) (h₁ : j₁ < period (gen n N₁)) (h₂0 : 0 ≤ j₂) (h₂ : j₂ < period (gen n N₂))
    (hne : (N₁, j₁) ≠ (N₂, j₂)) {F₁ F₂ : C} (hF₁ : IsResidualObject k n E N₁ j₁ F₁)
    (hF₂ : IsResidualObject k n E N₂ j₂ F₂) : ExtVanish F₁ F₂ := by
  have hqn₁ : (period (gen n N₁) : ℤ) < n := by exact_mod_cast hN₁.2
  have hqn₂ : (period (gen n N₂) : ℤ) < n := by exact_mod_cast hN₂.2
  have hres := prop_3_1_residual_proof hk hkn hB hN₂ h₂0 h₂ hF₂
  obtain ⟨Y₁, a₁, b₁, c₁, hT₁, hY₁⟩ := hF₁.low
  refine extVanish_left_ext₃ hT₁ (extVanish_hull_left
    (fun X hX => hres X (residual_low_le h₁0 (by omega) hX)) hY₁) ?_
  by_cases hj : j₂ < j₁
  · obtain ⟨Y, a, b, c, hT, hY⟩ := hF₂.low
    refine extVanish_right_ext₃ hT ?_ ?_
    · refine extVanish_hull_right ?_ hY
      rintro _ ⟨A, s, hA, rfl, hs⟩
      exact residual_extVanish_long_right hk hkn hB hN₁.1 hA (by omega) (by omega)
    · refine residual_extVanish hk hkn hB hN₁.1 hN₂.1 (by omega) (by omega) ?_
      rintro ⟨-, hd⟩
      have := Int.le_of_dvd (by omega) hd
      omega
  · obtain ⟨Y, a, b, c, hT, hY⟩ := hF₂.high
    refine extVanish_right_ext₃ hT ?_ ?_
    · refine ExtVanish.shift_right ?_ _
      refine residual_extVanish hk hkn hB hN₁.1 hN₂.1 (by omega) (by omega) ?_
      rintro ⟨rfl, hd⟩
      have := Int.le_of_dvd (by omega) hd
      exact hne (Prod.ext rfl (by simp only; omega))
    · refine extVanish_hull_right ?_ hY
      rintro _ ⟨A, s, hA, rfl, hs⟩
      exact residual_extVanish_long_right hk hkn hB hN₁.1 hA (by omega) (by omega)

/-- Proposition 3.1(3): `Σ^ν U^*(j)` lies in the subcategory generated by `F_ν^j` and `ℜ`. -/
theorem prop_3_1_generates_proof (hkn : k < n) {N : Finset ℤ} (hN : IsShortDiagram k n N) {j : ℤ}
    (hj0 : 0 ≤ j) (hj : j < period (gen n N)) {F : C} (hF : IsResidualObject k n E N j F) :
    hull (fun Y => Y = F ∨ rectangularGenerators k n E Y) (E (translate N j)) := by
  have hqn : (period (gen n N) : ℤ) < n := by exact_mod_cast hN.2
  obtain ⟨Y, a, b, c, hT, hY⟩ := hF.low
  refine hull_ext₂ hT (hull_le_hull (fun X hX => subset_hull ?_) hY) (subset_hull (Or.inl rfl))
  exact Or.inr (residual_low_le hj0 (by omega) hX)

end ResidualGrassmannian
