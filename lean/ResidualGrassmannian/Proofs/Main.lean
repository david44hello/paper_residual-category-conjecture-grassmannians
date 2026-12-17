-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Proofs.Basic
public import ResidualGrassmannian.Proofs.MinLex
public import ResidualGrassmannian.Proofs.BoxClosed
public import ResidualGrassmannian.Proofs.Dag
public import ResidualGrassmannian.Proofs.Suffix
public import ResidualGrassmannian.Proofs.ExtremalBlock
public import ResidualGrassmannian.Proofs.CoveredFamilies
public import ResidualGrassmannian.Proofs.Hull
public import ResidualGrassmannian.Proofs.Fullness
public import ResidualGrassmannian.Proofs.Residual
public import ResidualGrassmannian.Proofs.Reduction

@[expose] public section

namespace ResidualGrassmannian

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Finset

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C] [IsTriangulated C]
  {E : Finset ℤ → C}

variable {k n : ℕ}

/-! ## Short diagrams and their periodic sets -/

/-- The smallest element of an upper triangular diagram is `0`. -/
theorem main_minZ_eq_zero (hk : 0 < k) {M : Finset ℤ} (hM : IsMinUpperTriangular k n M) :
    minZ M = 0 :=
  minZ_eq (minlex_zero_mem hk hM.diagram hM.upper) fun _ hx =>
    (Finset.mem_Ico.1 (hM.diagram.subset hx)).1

/-- The distinguished minimum of the periodic set of a minimal upper triangular diagram is `0`. -/
theorem main_aStar_gen (hk : 0 < k) (hkn : k < n) {M : Finset ℤ}
    (hM : IsMinUpperTriangular k n M) : aStar k n (gen n M) = 0 := by
  have hn : 0 < n := hk.trans hkn
  have hper := (minlex_isConfig hM.diagram).gen_periodic hn
  obtain ⟨Z, hZ, hZM⟩ := (lemma_2_2_1_generators_proof hk hkn).surjOn
    (show (M, (0 : ℤ)) ∈ {q : Finset ℤ × ℤ | IsMinUpperTriangular k n q.1 ∧ 0 ≤ q.2 ∧
      q.2 < period (gen n q.1)} from
      ⟨hM, le_rfl, Int.natCast_pos.2 (hper.period_spec hn).1⟩)
  rw [Set.mem_ofPred_eq] at hZ
  obtain ⟨h1, h2⟩ := Prod.mk.inj hZM
  have hgen : gen n M = Z := by
    ext r
    have h3 := minlex_mem_gen_diagramAt hn hZ (aStar k n Z) r
    rwa [h1, h2, add_zero] at h3
  rw [hgen, h2]

/-- The periodic set of a short diagram, normalized. -/
theorem main_isShort (hk : 0 < k) (hkn : k < n) {M : Finset ℤ} (hM : IsShortDiagram k n M) :
    IsShort k n (gen n M) :=
  ⟨(minlex_isConfig hM.1.diagram).gen_periodic (hk.trans hkn), main_aStar_gen hk hkn hM.1, hM.2⟩

/-- A minimal upper triangular diagram is the window at `0` of its periodic set. -/
theorem main_window_zero (hk : 0 < k) {M : Finset ℤ} (hM : IsMinUpperTriangular k n M) :
    window n (gen n M) 0 = M := by
  have h := (window_gen_proof hk (minlex_isConfig hM.diagram)).2
  rwa [main_minZ_eq_zero hk hM] at h

/-- The starting vertex of a short diagram is its translate by the period. -/
theorem main_startVertex (hk : 0 < k) (hkn : k < n) {M : Finset ℤ}
    (hM : IsShortDiagram k n M) :
    startVertex n (gen n M) = translate M (period (gen n M)) := by
  have hper := (main_isShort hk hkn hM).periodicSet.period_spec (hk.trans hkn)
  ext r
  have h := hper.2.2 (r - period (gen n M))
  rw [sub_add_cancel] at h
  unfold startVertex
  rw [mem_window, mem_translate, minlex_mem_iff_gen hM.1.diagram.subset, h]
  refine and_congr_left fun _ => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

/-- A BASE vertex is the translate of a minimal upper triangular diagram `N` by some
`0 ≤ j < o(N)`. -/
theorem main_base_eq (hk : 0 < k) (hkn : k < n) {B : Finset ℤ} (hB : IsConfig k n B)
    (hbase : IsBase k n B) :
    ∃ (N : Finset ℤ) (j : ℤ), IsMinUpperTriangular k n N ∧ 0 ≤ j ∧ j < period (gen n N) ∧
      period (gen n N) = period (gen n B) ∧ B = translate N j := by
  have hn : 0 < n := hk.trans hkn
  have hZ := hB.gen_periodic hn
  obtain ⟨h1, h2, h3⟩ := (lemma_2_2_1_generators_proof hk hkn).mapsTo
    (show gen n B ∈ {Z | IsPeriodicSet k n Z} from hZ)
  refine ⟨_, _, h1, h2, h3,
    minlex_period_translate (minlex_mem_gen_diagramAt hn hZ (aStar k n (gen n B))), ?_⟩
  have hbase' : minZ B = aStar k n (gen n B) := hbase
  have hwin := (window_gen_proof hk hB).2
  rw [hbase'] at hwin
  ext r
  dsimp only
  unfold diagramAt
  rw [mem_translate, mem_translate, sub_neg_eq_add, sub_add_cancel, hwin]

/-- A proper divisor of `n` that is larger than another divisor has sum less than `n` with it. -/
theorem main_period_add_lt {p q : ℕ} (hq : q ∣ n) (hpq : p < q) (hqn : q < n) : p + q < n := by
  obtain ⟨e, he⟩ := hq
  have he2 : 2 ≤ e := by
    by_contra hcon
    have : q * e ≤ q * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have : q * 2 ≤ q * e := Nat.mul_le_mul_left _ he2
  omega

/-! ## Induction along the reduction graph -/

omit [IsTriangulated C] in
/-- One staircase step: if a triangulated subcategory contains the objects of all successors of a
vertex that is not BASE, then it contains the object of the vertex. -/
theorem main_staircase_step (hk : 0 < k) (hS : StaircaseInput k n E) {X : Finset ℤ}
    (hX : IsConfig k n X) (hbase : ¬ IsBase k n X) {Q : ObjectProperty C}
    (hQ : Q.IsTriangulated) (hQ' : Q.IsClosedUnderIsomorphisms)
    (h : ∀ Y, Edge k n X Y → Q (E Y)) : Q (E X) := by
  have hne := hX.nonempty hk
  rcases lt_trichotomy (minZ X) (aStar k n (gen n X)) with hT | hB | hH
  · have hmem := minZ_mem hne
    have hstep := hS (X.erase (minZ X)) (minZ X + n)
      (by rw [Finset.card_erase_add_one hmem, hX.card]) (fun s hs => ?_) Q hQ hQ'
      (fun v hv1 hv2 hv => h _ (Or.inl ⟨hT, v, by omega, hv2.le, fun hvX =>
        hv (Finset.mem_erase.2 ⟨by omega, hvX⟩), rfl⟩))
    · rw [add_sub_cancel_right, Finset.insert_erase hmem] at hstep
      refine hstep.1 (h _ (Or.inl ⟨hT, minZ X + n, ?_, le_rfl, fun hvX =>
        lt_irrefl _ (hX.lt_minZ_add hk hvX), rfl⟩))
      have := hX.lt_minZ_add hk hmem
      omega
    · obtain ⟨hs1, hs2⟩ := Finset.mem_erase.1 hs
      have h1 := minZ_le hs2
      have h2 := hX.lt_minZ_add hk hs2
      omega
  · exact absurd hB hbase
  · have hmem := maxZ_mem hne
    have hstep := hS (X.erase (maxZ X)) (maxZ X)
      (by rw [Finset.card_erase_add_one hmem, hX.card]) (fun s hs => ?_) Q hQ hQ'
      (fun v hv1 hv2 hv => h _ (Or.inr ⟨hH, v, hv1.le, hv2, fun hvX =>
        hv (Finset.mem_erase.2 ⟨by omega, hvX⟩), rfl⟩))
    · rw [Finset.insert_erase hmem] at hstep
      have h1 := hX.span _ hmem _ hmem
      refine hstep.2 (h _ (Or.inr ⟨hH, maxZ X - n, le_rfl, by omega, fun hvX => ?_, rfl⟩))
      have := hX.span _ hvX _ hmem
      omega
    · obtain ⟨hs1, hs2⟩ := Finset.mem_erase.1 hs
      have h1 := le_maxZ hs2
      have h2 := hX.span _ hs2 _ hmem
      omega

omit [IsTriangulated C] in
/-- Induction along the finite acyclic reduction graph: a triangulated subcategory that contains
the objects of all BASE vertices reachable from `X` contains the object of `X`. -/
theorem main_graph_induction (hk : 0 < k) (hkn : k < n) (hS : StaircaseInput k n E)
    {Q : ObjectProperty C} (hQ : Q.IsTriangulated) (hQ' : Q.IsClosedUnderIsomorphisms)
    {X : Finset ℤ} (hX : InBox k n X)
    (h : ∀ B, Reaches k n X B → IsBase k n B → Q (E B)) : Q (E X) := by
  obtain ⟨hfin, hacyc, -⟩ := thm_2_3_4_dag_proof (k := k) (n := n) hk hkn
  have : Finite {Y | InBox k n Y} := hfin
  let R : {Y | InBox k n Y} → {Y | InBox k n Y} → Prop := fun Y Y' =>
    Relation.TransGen (Edge k n) Y'.1 Y.1
  have : IsTrans _ R := ⟨fun _ _ _ h1 h2 => Relation.TransGen.trans h2 h1⟩
  have : Std.Irrefl R := ⟨fun Y hY => hacyc Y.1 Y.2 hY⟩
  have hwf : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  suffices key : ∀ Y : {Y | InBox k n Y}, Reaches k n X Y.1 → Q (E Y.1) from key ⟨X, hX⟩ .refl
  intro Y
  induction Y using hwf.induction with
  | _ Y ih =>
    intro hXY
    by_cases hbase : IsBase k n Y.1
    · exact h _ hXY hbase
    · exact main_staircase_step hk hS Y.2.config hbase hQ hQ' fun Y' hY' =>
        ih ⟨Y', thm_2_3_1_proof hk hkn Y.2 hY'⟩ (.single hY') (hXY.tail hY')

/-! ## The main theorem -/

/-- Corollary 1.3, for one short diagram of an arbitrary Grassmannian: if `μ` and all short diagrams
of strictly larger period satisfy `c_max = n - p` or the extremal-block hypothesis, then the Short
Diagrams Conjecture holds for `μ`. -/
theorem cor_1_3_proof {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] (hk : 0 < k) (hkn : k < n)
    (hS : StaircaseInput k n E) (hB : BorelWeilBottInput k n E) (hV : KapranovVanishing k n E)
    (hE : KapranovExceptional k n E 𝕜) (hD : ShortExtInput k n E 𝕜)
    {Θ : ℤ → C ⥤ C} [∀ t, (Θ t).CommShift ℤ] (hΘ : TwistInput E Θ) {M : Finset ℤ}
    (hM : IsShortDiagram k n M)
    (hyp : ∀ N, IsShortDiagram k n N → (N = M ∨ period (gen n M) < period (gen n N)) →
      cMax k n (gen n N) = n - period (gen n N) ∨ ExtremalBlock k n (gen n N)) :
    ShortDiagramsProperty k n E M := by
  have hn : 0 < n := hk.trans hkn
  obtain ⟨m, hm⟩ : ∃ m, n - period (gen n M) = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing M with
  | _ m ih =>
    have hZ := main_isShort hk hkn hM
    have hlt : ∀ X, Reaches k n (startVertex n (gen n M)) X → gen n X ≠ gen n M →
        period (gen n M) < period (gen n X) := by
      intro X hX
      rcases hyp M hM (Or.inl rfl) with h | h
      · exact (prop_4_2_proof hk hkn hZ h hX).2.2.2
      · exact (prop_4_3_proof hk hkn hZ h hX).2.2.2
    refine reduction_core hk hkn hB hV hE hD hΘ hM
      {q | IsShortDiagram k n q.1 ∧ period (gen n M) < period (gen n q.1) ∧ 0 ≤ q.2 ∧
        q.2 < period (gen n q.1)} ?_ ?_
    · rintro ⟨N, j⟩ ⟨hN, hMN, hj0, hj⟩
      dsimp only at hN hMN hj0 hj ⊢
      have hNn : period (gen n N) < n := hN.2
      refine ⟨hN, fun h => ?_, ?_, hj0, hj, Or.inr ?_⟩
      · rw [h] at hMN
        exact lt_irrefl _ hMN
      · refine ih _ (by omega) hN (fun N' hN' h => hyp N' hN' (Or.inr ?_)) rfl
        rcases h with rfl | h
        · exact hMN
        · exact hMN.trans h
      · exact main_period_add_lt
          ((main_isShort hk hkn hN).periodicSet.period_spec hn).2.1 hMN hNn
    · rw [← main_startVertex hk hkn hM]
      refine main_graph_induction hk hkn hS (hull_isTriangulated _)
        (hull_isClosedUnderIsomorphisms _) (startVertex_head_proof hk hkn hZ).1 ?_
      intro B hMB hbase
      have hbox := dag_reaches_inBox hk hkn (startVertex_head_proof hk hkn hZ).1 hMB
      by_cases hgen : gen n B = gen n M
      · have hBM : B = M := by
          have hbase' : minZ B = aStar k n (gen n B) := hbase
          have hwin := (window_gen_proof hk hbox.config).2
          rw [hbase', hgen, main_aStar_gen hk hkn hM.1, main_window_zero hk hM.1] at hwin
          exact hwin.symm
        exact subset_hull (Or.inl (by rw [hBM]))
      · have hper := hlt B hMB hgen
        obtain ⟨N, j, hN, hj0, hj, hNB, rfl⟩ := main_base_eq hk hkn hbox.config hbase
        rw [← hNB] at hper
        have hNn : period (gen n N) ≤ n := Nat.le_of_dvd hn
          (((minlex_isConfig hN.diagram).gen_periodic hn).period_spec hn).2.1
        rcases hNn.eq_or_lt with h | h
        · exact subset_hull (Or.inr (Or.inl ⟨N, j, ⟨hN, h⟩, hj0, by rwa [h] at hj, rfl⟩))
        · exact subset_hull (Or.inr (Or.inr ⟨(N, j), ⟨⟨hN, h⟩, hper, hj0, hj⟩, rfl⟩))

/-- Theorem 1.1(2), first part: in every covered family the Short Diagrams Conjecture holds for every
short diagram. -/
theorem thm_1_1_short_diagrams_proof {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] (hk : 0 < k) (hkn : k < n)
    (hc : Covered k n) (hS : StaircaseInput k n E) (hB : BorelWeilBottInput k n E)
    (hV : KapranovVanishing k n E) (hE : KapranovExceptional k n E 𝕜)
    (hD : ShortExtInput k n E 𝕜) {Θ : ℤ → C ⥤ C} [∀ t, (Θ t).CommShift ℤ]
    (hΘ : TwistInput E Θ) {M : Finset ℤ} (hM : IsShortDiagram k n M) :
    ShortDiagramsProperty k n E M := by
  exact cor_1_3_proof hk hkn hS hB hV hE hD hΘ hM fun N hN _ =>
    lemma_5_1_proof hk hkn hc (main_isShort hk hkn hN)

/-- Theorem 1.1(2), second part: in every covered family the residual category is generated by a
completely orthogonal exceptional collection `F_μ^i`, indexed by the short diagrams `μ` and
`0 ≤ i < o(μ)`. Its length is computed in `residual_length`. -/
theorem thm_1_1_residual_proof {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] (hk : 0 < k) (hkn : k < n)
    (hc : Covered k n) (hS : StaircaseInput k n E) (hK : KapranovGeneration k n E)
    (hB : BorelWeilBottInput k n E) (hV : KapranovVanishing k n E)
    (hE : KapranovExceptional k n E 𝕜) (hD : ShortExtInput k n E 𝕜) {Θ : ℤ → C ⥤ C}
    [∀ t, (Θ t).CommShift ℤ] (hΘ : TwistInput E Θ) :
    ∃ F : residualIndex k n → C,
      (∀ q, IsResidualObject k n E q.1.1 q.1.2 (F q)) ∧
      (∀ q, IsExceptional 𝕜 (F q)) ∧
      (∀ q q', q ≠ q' → ExtVanish (F q) (F q')) ∧
      ∀ Y : C, residualCategory k n E Y ↔ hull (fun X => ∃ q, X = F q) Y := by
  have hF : ∀ q : residualIndex k n, ∃ F : C, IsResidualObject k n E q.1.1 q.1.2 F := fun q =>
    residual_object_exists_proof hk hkn hB hD hΘ q.2.1
      (thm_1_1_short_diagrams_proof hk hkn hc hS hB hV hE hD hΘ q.2.1) q.2.2.1 q.2.2.2
  choose F hF using hF
  refine ⟨F, hF, fun q => prop_3_1_exceptional_proof hk hkn hB hV hE q.2.1 q.2.2.1 q.2.2.2 (hF q),
    fun q q' hne => prop_3_1_orthogonal_proof hk hkn hB q.2.1 q'.2.1 q.2.2.1 q.2.2.2 q'.2.2.1
      q'.2.2.2 (fun h => hne (Subtype.ext h)) (hF q) (hF q'), fun Y => ⟨fun hY => ?_, fun hY => ?_⟩⟩
  · have hres : ∀ X X', rectangularGenerators k n E X → (∃ q, X' = F q) → ExtVanish X X' := by
      rintro X _ hX ⟨q, rfl⟩
      exact prop_3_1_residual_proof hk hkn hB q.2.1 q.2.2.1 q.2.2.2 (hF q) X hX
    refine hull_chop_left hres (hull_le_hull ?_ (thm_1_1_fullness_proof hk hkn hS hK Y)) hY
    rintro _ ⟨A, s, hA, hs0, hs, rfl⟩
    have hn : 0 < n := hk.trans hkn
    have hAn : period (gen n A) ≤ n := Nat.le_of_dvd hn
      (((minlex_isConfig hA.diagram).gen_periodic hn).period_spec hn).2.1
    rcases hAn.eq_or_lt with h | h
    · exact subset_hull (Or.inl ⟨A, s, ⟨hA, h⟩, hs0, by rwa [h] at hs, rfl⟩)
    · refine hull_le_hull ?_ (prop_3_1_generates_proof hkn ⟨hA, h⟩ hs0 hs
        (hF ⟨(A, s), ⟨hA, h⟩, hs0, hs⟩))
      rintro X (rfl | hX)
      · exact subset_hull (Or.inr ⟨_, rfl⟩)
      · exact subset_hull (Or.inl hX)
  · intro X hX
    refine extVanish_hull_right ?_ hY
    rintro _ ⟨q, rfl⟩
    exact prop_3_1_residual_proof hk hkn hB q.2.1 q.2.2.1 q.2.2.2 (hF q) X hX

end ResidualGrassmannian
