-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Defs.Graph
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.CategoryTheory.Triangulated.Triangulated

/-!
# The derived-category side

Lean's library has no derived category of coherent sheaves on a Grassmannian. The categorical
theorems are therefore stated for an abstract preadditive triangulated category `C` (with
`[Field 𝕜] [Linear 𝕜 C]` for the 7 declarations using exceptionality, 1-dimensional `Ext`, or
trivial Serre functor, and `[∀ m : ℤ, (shiftFunctor C m).Linear 𝕜]` additionally for
`thm_1_1_serre`; the other 10 declarations in `section Derived` need no field linearity), together
with a family of objects `E : Finset ℤ → C` indexed by all finite subsets of `ℤ` (and
`TwistInput.obj` quantifies over all `X : Finset ℤ`). On configurations `X` with `k` elements and
span less than `n` (`IsConfig k n X`), the intended external geometric interpretation in
`C = D^b(Gr(k, n))` is `E X = Σ^{α(X - t)} U^*(t)` with `t = min X` (outside that domain the
geometric interpretation can take zero). That `D^b(Gr(k, n))` satisfies these published inputs is
external and is not formalized in Lean. The published facts used by the proofs are the definitions
in the section "Published inputs"; each theorem lists only the ones it needs as hypotheses.
-/

@[expose] public section

namespace ResidualGrassmannian

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Finset

universe v u

/-! ## Generated subcategories and vanishing of graded Hom spaces -/

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]

/-- The smallest triangulated subcategory, closed under isomorphisms, that contains the objects
satisfying `P`. -/
def hull (P : ObjectProperty C) : ObjectProperty C := fun X =>
  ∀ Q : ObjectProperty C, Q.IsTriangulated → Q.IsClosedUnderIsomorphisms → P ≤ Q → Q X

/-- `Ext^r(X, Y) = 0` for all integers `r`. -/
def ExtVanish (X Y : C) : Prop := ∀ (r : ℤ) (f : X ⟶ Y⟦r⟧), f = 0

/-- `X` is exceptional over `𝕜`: it is nonzero, `Ext^r(X, X) = 0` for `r ≠ 0`, and every
endomorphism is a scalar. -/
structure IsExceptional (𝕜 : Type*) [Field 𝕜] [Linear 𝕜 C] (X : C) : Prop where
  ne_zero : ¬ IsZero X
  vanish : ∀ r : ℤ, r ≠ 0 → ∀ f : X ⟶ X⟦r⟧, f = 0
  scalar : ∀ f : X ⟶ X, ∃ c : 𝕜, f = c • 𝟙 X

end General

/-! ## Inclusion of diagrams and the weights of the Borel-Weil-Bott theorem -/

/-- Inclusion `λ ⊆ μ` of Young diagrams, in terms of shifted subsets. -/
def Contained (k : ℕ) (A B : Finset ℤ) : Prop := ∀ i : Fin k, parts k A i ≤ parts k B i

/-- The number `k (n - k) / d` with `d = n / period (gen n A)`, for a diagram of period `p = n / d`.
For `0 < k < n` and any diagram `A`, this natural-number division is exact (`d ∣ Nat.gcd k n`,
proved as `length_index_dvd` in the supporting proof library `Proofs/Length.lean`). -/
noncomputable def extDegree (k n : ℕ) (A : Finset ℤ) : ℕ :=
  k * (n - k) / (n / period (gen n A))

/-- The `i`-th entry `α_i + n - i` (with `i` counted from `1`, and `α = β - (t, ..., t)`) of the
sequence to which the Borel-Weil-Bott theorem on `Gr(k, n)` is applied. -/
def bottEntry {k : ℕ} (n : ℕ) (β : Fin k → ℤ) (t : ℤ) (i : Fin k) : ℤ :=
  β i - t + n - ((i : ℕ) + 1)

/-- Necessary weight and cohomology-degree conditions on an antitone weight `β : Fin k → ℤ` arising
from a nonzero shifted morphism between twisted Schur bundles of shifted subsets `A`, `B` at twist
difference `t`: Weyl's tensor-product inequalities (3.0) together with Borel-Weil-Bott
nonsingularity and inversion count `r`. These are necessary conditions only; satisfying
`IsBottWeight` alone does not realize a constituent in `Σ^λ U ⊗ Σ^μ U^*`. -/
structure IsBottWeight (k n : ℕ) (A B : Finset ℤ) (t : ℤ) (β : Fin k → ℤ) (r : ℤ) : Prop where
  antitone : Antitone β
  upper : ∀ i j : Fin k, ∀ h : (i : ℕ) + j < k, β ⟨i + j, h⟩ ≤ parts k B i - parts k A j.rev
  lower : ∀ i j : Fin k, ∀ h : (i : ℕ) + j < k,
    parts k B i.rev - parts k A j ≤ β (Fin.rev ⟨i + j, h⟩)
  nonsingular : ∀ i, bottEntry n β t i < 0 ∨ (n : ℤ) - k ≤ bottEntry n β t i
  degree : r = ∑ i, (((Finset.Ico 0 ((n : ℤ) - k)).filter (bottEntry n β t i < ·)).card : ℤ)

/-! ## The subcategories of the paper -/

section Subcategories

variable {C : Type u} [Category.{v} C] (k n : ℕ) (E : Finset ℤ → C)

/-- The minimal upper triangular diagrams with orbit of full length `n`. -/
def IsLong (A : Finset ℤ) : Prop := IsMinUpperTriangular k n A ∧ period (gen n A) = n

/-- The short diagrams: minimal upper triangular with orbit length less than `n`. -/
def IsShortDiagram (A : Finset ℤ) : Prop := IsMinUpperTriangular k n A ∧ period (gen n A) < n

/-- The generators `Σ^λ U^*(s)`, `0 ≤ s < o(λ)`, of Fonarev's collection `𝒜`. -/
def lefschetzGenerators : ObjectProperty C := fun Y =>
  ∃ (A : Finset ℤ) (s : ℤ), IsMinUpperTriangular k n A ∧ 0 ≤ s ∧ s < period (gen n A) ∧
    Y = E (translate A s)

/-- The generators `Σ^λ U^*(s)`, `o(λ) = n`, `0 ≤ s < n`, of the rectangular part `ℜ`. -/
def rectangularGenerators : ObjectProperty C := fun Y =>
  ∃ (A : Finset ℤ) (s : ℤ), IsLong k n A ∧ 0 ≤ s ∧ s < n ∧ Y = E (translate A s)

/-- The generators of the subcategory `𝒦_μ` of the Short Diagrams Conjecture, with `p = o(μ)`:
`Σ^λ U^*(s)` with `o(λ) = n` and either `s = -p` and `λ ⊋ μ`, or `-p < s < 0`, or `s = 0` and
`λ ⊊ μ`. -/
def shortGenerators (M : Finset ℤ) : ObjectProperty C := fun Y =>
  ∃ (A : Finset ℤ) (s : ℤ), IsLong k n A ∧ Y = E (translate A s) ∧
    ((s = -(period (gen n M) : ℤ) ∧ Contained k M A ∧ A ≠ M) ∨
      (-(period (gen n M) : ℤ) < s ∧ s < 0) ∨
      (s = 0 ∧ Contained k A M ∧ A ≠ M))

/-- The generators of the low part of `𝒦_ν(j)`: `E (translate A s)` with `IsLong k n A` and either
`0 ≤ s < j` or (`s = j ∧ Contained k A N ∧ A ≠ N`). When `0 ≤ j`, all twists lie in `[0, j]`. -/
def lowGenerators (N : Finset ℤ) (j : ℤ) : ObjectProperty C := fun Y =>
  ∃ (A : Finset ℤ) (s : ℤ), IsLong k n A ∧ Y = E (translate A s) ∧
    ((0 ≤ s ∧ s < j) ∨ (s = j ∧ Contained k A N ∧ A ≠ N))

/-- The generators of the high part of `𝒦_ν(j)`: `E (translate A s)` with `IsLong k n A` and either
(`s = j - period (gen n N) ∧ Contained k N A ∧ A ≠ N`) or `j - period (gen n N) < s < 0`. When
`j < period (gen n N)`, all twists lie in `[j - o(ν), -1]`. -/
def highGenerators (N : Finset ℤ) (j : ℤ) : ObjectProperty C := fun Y =>
  ∃ (A : Finset ℤ) (s : ℤ), IsLong k n A ∧ Y = E (translate A s) ∧
    ((s = j - period (gen n N) ∧ Contained k N A ∧ A ≠ N) ∨
      (j - period (gen n N) < s ∧ s < 0))

end Subcategories

/-! ## The two conjectures of Kuznetsov and Smirnov -/

section Conjectures

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
  (k n : ℕ) (E : Finset ℤ → C)

/-- The Short Diagrams Conjecture for the diagram `μ` with shifted subset `M` and `p = o(μ)`: for
every distinguished triangle `K ⟶ Σ^μ U^* ⟶ Σ^μ U^*(-p)[k(n-k)/d] ⟶ K[1]` with nonzero second
map, the object `K` lies in `𝒦_μ`. -/
def ShortDiagramsProperty (M : Finset ℤ) : Prop :=
  ∀ (K : C) (i : K ⟶ E M)
    (φ : E M ⟶ (E (translate M (-(period (gen n M) : ℤ))))⟦(extDegree k n M : ℤ)⟧)
    (δ : (E (translate M (-(period (gen n M) : ℤ))))⟦(extDegree k n M : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧),
    φ ≠ 0 → Triangle.mk i φ δ ∈ distTriang C → hull (shortGenerators k n E M) K

/-- Two existential distinguished-triangle conditions characterizing a residual object `F_ν^j`:
the first vertex of (3.1) lies in `hull (lowGenerators k n E N j)`, and the second vertex of (3.2)
lies in `hull (highGenerators k n E N j)`. The record itself imposes neither `IsShortDiagram` nor
`0 ≤ j < period (gen n N)`; under those separate premises supplied by the theorems, the two
generator predicates correspond to the parts of `𝒦_ν(j)` with twists in `[0, j]` and
`[j - q, -1]`. -/
structure IsResidualObject (N : Finset ℤ) (j : ℤ) (F : C) : Prop where
  low : ∃ (Y : C) (a : Y ⟶ E (translate N j)) (b : E (translate N j) ⟶ F) (c : F ⟶ Y⟦(1 : ℤ)⟧),
    Triangle.mk a b c ∈ distTriang C ∧ hull (lowGenerators k n E N j) Y
  high : ∃ (Y : C)
    (a : (E (translate N (j - period (gen n N))))⟦(extDegree k n N : ℤ) - 1⟧ ⟶ Y)
    (b : Y ⟶ F)
    (c : F ⟶ ((E (translate N (j - period (gen n N))))⟦(extDegree k n N : ℤ) - 1⟧)⟦(1 : ℤ)⟧),
    Triangle.mk a b c ∈ distTriang C ∧ hull (highGenerators k n E N j) Y

/-- The generators `Σ^λ U^*`, `o(λ) = n`, of the block `𝔞`. -/
def unitGenerators : ObjectProperty C := fun Y => ∃ A : Finset ℤ, IsLong k n A ∧ Y = E A

/-- `Y` is the left mutation `L_𝔞(X)`: there is a distinguished triangle `A ⟶ X ⟶ Y ⟶ A[1]` with `A`
in the subcategory `𝔞` and `Ext^•(𝔞, Y) = 0`. -/
def IsLeftMutation (X Y : C) : Prop :=
  (∃ (A : C) (a : A ⟶ X) (b : X ⟶ Y) (c : Y ⟶ A⟦(1 : ℤ)⟧),
    Triangle.mk a b c ∈ distTriang C ∧ hull (unitGenerators k n E) A) ∧
  ∀ X', unitGenerators k n E X' → ExtVanish X' Y

/-- The identity is a Serre functor of the full subcategory `P`: there are linear isomorphisms
`Hom(X, Y) ≅ Hom(Y, X)^*` for all `X`, `Y` in `P`, natural in both variables. -/
def HasTrivialSerreFunctor (𝕜 : Type*) [Field 𝕜] [Linear 𝕜 C] (P : ObjectProperty C) : Prop :=
  ∃ η : ∀ X Y : C, P X → P Y → ((X ⟶ Y) ≃ₗ[𝕜] Module.Dual 𝕜 (Y ⟶ X)),
    ∀ (X X' Y Y' : C) (hX : P X) (hX' : P X') (hY : P Y) (hY' : P Y')
      (a : X' ⟶ X) (f : X ⟶ Y) (b : Y ⟶ Y') (g : Y' ⟶ X'),
      η X' Y' hX' hY' (a ≫ f ≫ b) g = η X Y hX hY f (b ≫ g ≫ a)

/-- The residual category `ℛ = ℜ^⊥`: the objects `Y` with `Ext^•(ℜ, Y) = 0`. -/
def residualCategory : ObjectProperty C := fun Y =>
  ∀ X, rectangularGenerators k n E X → ExtVanish X Y

/-- The index set of the residual objects: pairs of a short diagram `μ` and `0 ≤ i < o(μ)`. -/
def residualIndex : Set (Finset ℤ × ℤ) :=
  {q | IsShortDiagram k n q.1 ∧ 0 ≤ q.2 ∧ q.2 < period (gen n q.1)}

end Conjectures

/-! ## Published inputs -/

section Inputs

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
  (k n : ℕ) (E : Finset ℤ → C)

/-- Staircase complexes (Fonarev, Izv. Math. 77 (2013), Proposition 5.3; Kuznetsov and Smirnov,
Proc. Lond. Math. Soc. 120 (2020), Proposition 4.10; Fonarev, Russian Math. Surveys 79 (2024),
Proposition 2.11), in the form used here. Let `S` have `k - 1`
elements, all in `(M - n, M)`. If a triangulated subcategory contains the objects of `S ∪ {v}` for
all `v ∈ (M - n, M)` outside `S`, then it contains the object of `S ∪ {M}` if and only if it
contains the object of `S ∪ {M - n}`. -/
def StaircaseInput : Prop :=
  ∀ (S : Finset ℤ) (M : ℤ), S.card + 1 = k → (∀ s ∈ S, M - n < s ∧ s < M) →
    ∀ Q : ObjectProperty C, Q.IsTriangulated → Q.IsClosedUnderIsomorphisms →
      (∀ v, M - n < v → v < M → v ∉ S → Q (E (insert v S))) →
        (Q (E (insert M S)) ↔ Q (E (insert (M - n) S)))

/-- Kapranov's theorem (Invent. Math. 92 (1988)), generation: the bundles `Σ^λ U^*` of all
diagrams in the `k × (n - k)` rectangle generate the category. -/
def KapranovGeneration : Prop :=
  ∀ X : C, hull (fun Y => ∃ A, IsDiagram k n A ∧ Y = E A) X

/-- Kapranov's theorem, vanishing: `Ext^•(Σ^λ U^*(s), Σ^μ U^*(s)) = 0` unless `λ ⊆ μ`. -/
def KapranovVanishing : Prop :=
  ∀ (A B : Finset ℤ) (s : ℤ), IsDiagram k n A → IsDiagram k n B → ¬ Contained k A B →
    ExtVanish (E (translate A s)) (E (translate B s))

/-- Kapranov's theorem: the bundles `Σ^λ U^*(s)` are exceptional. -/
def KapranovExceptional (𝕜 : Type*) [Field 𝕜] [Linear 𝕜 C] : Prop :=
  ∀ (A : Finset ℤ) (s : ℤ), IsDiagram k n A → IsExceptional 𝕜 (E (translate A s))

/-- The Littlewood-Richardson decomposition with Weyl's inequalities, and the Borel-Weil-Bott
theorem on `Gr(k, n)`: if `Ext^r(Σ^λ U^*(s + t), Σ^μ U^*(s)) ≠ 0` with `0 < t < n`, then some weight
`β` has the properties listed in `IsBottWeight`. -/
def BorelWeilBottInput : Prop :=
  ∀ (A B : Finset ℤ) (s t r : ℤ), IsDiagram k n A → IsDiagram k n B → 0 < t → t < n →
    ∀ f : E (translate A (s + t)) ⟶ (E (translate B s))⟦r⟧, f ≠ 0 →
      ∃ β : Fin k → ℤ, IsBottWeight k n A B t β r

/-- For a short diagram `μ` of period `p = n / d` the space
`Ext^{k(n-k)/d}(Σ^μ U^*(s + p), Σ^μ U^*(s))` is one-dimensional (Fonarev, Lemma 5.1; Kuznetsov and
Smirnov, Section 4.1). -/
def ShortExtInput (𝕜 : Type*) [Field 𝕜] [Linear 𝕜 C] : Prop :=
  ∀ (M : Finset ℤ) (s : ℤ), IsShortDiagram k n M →
    ∃ φ : E (translate M (s + period (gen n M))) ⟶
        (E (translate M s))⟦(extDegree k n M : ℤ)⟧,
      φ ≠ 0 ∧ ∀ ψ : E (translate M (s + period (gen n M))) ⟶
        (E (translate M s))⟦(extDegree k n M : ℤ)⟧, ∃ c : 𝕜, ψ = c • φ

/-- Serre duality on `Gr(k, n)`, whose canonical bundle is `O(-n)`, in the form used here: for two
diagrams, `Ext^•(Σ^μ U^*(s), Σ^λ U^*(s)) = 0` implies `Ext^•(Σ^λ U^*(s + n), Σ^μ U^*(s)) = 0`. -/
def SerreInput : Prop :=
  ∀ (A B : Finset ℤ) (s : ℤ), IsDiagram k n A → IsDiagram k n B →
    ExtVanish (E (translate B s)) (E (translate A s)) →
      ExtVanish (E (translate A (s + n))) (E (translate B s))

/-- The twists `F ↦ F(t)`: for each `t : ℤ`, a full triangulated functor `Θ t` equipped with
`[∀ t, (Θ t).CommShift ℤ]` and a nonempty objectwise isomorphism
`(Θ t).obj (E X) ≅ E (translate X t)` for every `X : Finset ℤ`. No functorial group law on `Θ` is
assumed in this record. -/
structure TwistInput (Θ : ℤ → C ⥤ C) [∀ t, (Θ t).CommShift ℤ] : Prop where
  triangulated : ∀ t, (Θ t).IsTriangulated
  full : ∀ t, (Θ t).Full
  obj : ∀ (t : ℤ) (X : Finset ℤ), Nonempty ((Θ t).obj (E X) ≅ E (translate X t))

end Inputs

end ResidualGrassmannian
