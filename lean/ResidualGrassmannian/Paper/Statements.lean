-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Defs.Periodic
public import ResidualGrassmannian.Defs.Graph
public import ResidualGrassmannian.Defs.Derived
public import ResidualGrassmannian.Defs.InvariantSets
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import ResidualGrassmannian.Proofs.BoxClosed
public import ResidualGrassmannian.Proofs.CoveredFamilies
public import ResidualGrassmannian.Proofs.Dag
public import ResidualGrassmannian.Proofs.Diagrams
public import ResidualGrassmannian.Proofs.Dominance
public import ResidualGrassmannian.Proofs.ExtremalBlock
public import ResidualGrassmannian.Proofs.Fullness
public import ResidualGrassmannian.Proofs.InvariantSets
public import ResidualGrassmannian.Proofs.Length
public import ResidualGrassmannian.Proofs.Lyapunov
public import ResidualGrassmannian.Proofs.Main
public import ResidualGrassmannian.Proofs.MinLex
public import ResidualGrassmannian.Proofs.Polarization
public import ResidualGrassmannian.Proofs.Reduction
public import ResidualGrassmannian.Proofs.Residual
public import ResidualGrassmannian.Proofs.Serre
public import ResidualGrassmannian.Proofs.Shifts
public import ResidualGrassmannian.Proofs.Suffix
public import ResidualGrassmannian.Proofs.Trichotomy
public import ResidualGrassmannian.Proofs.Weights

/-!
# Statements

One theorem per formalized claim, named by the paper's numbering. The statements of Sections 2, 4
and 5, Lemma 3.0's weight argument and the length formula concern subsets of `ℤ`, height functions
and the canonical reduction graph; they have no input from algebraic geometry. The statements on
the derived category take the published facts listed in `Defs/Derived.lean` as explicit hypotheses.
-/

@[expose] public section

namespace ResidualGrassmannian

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Finset

universe w v u

variable {k n : ℕ}

/-! ## Section 2.1-2.2: diagrams, heights and lexicographic shifts -/

/-- Section 2.2: the order `LexLT` on shifted subsets is the lexicographic order of partitions. -/
theorem lex_iff_parts_lex {A B : Finset ℤ} (hA : IsDiagram k n A) (hB : IsDiagram k n B) :
    LexLT A B ↔ toLex (parts k A) < toLex (parts k B) :=
  lex_iff_parts_lex_proof hA hB

/-- Section 1: the parts of a shifted subset of `[0, n - 1]` form a partition in the
`k × (n - k)` rectangle, and every such partition arises from exactly one shifted subset. -/
theorem parts_bijOn (hkn : k < n) :
    Set.BijOn (parts k) {A | IsDiagram k n A}
      {l : Fin k → ℤ | Antitone l ∧ ∀ i, 0 ≤ l i ∧ l i ≤ (n : ℤ) - k} :=
  parts_bijOn_proof hkn

/-- Section 2.2: the cyclic action on diagrams is the translation `Z ↦ Z + 1` of periodic sets. -/
theorem cyclicShift_translate (hk : 0 < k) (hkn : k < n) {A : Finset ℤ} (hA : IsDiagram k n A) :
    IsDiagram k n (cyclicShift n A) ∧ ∀ r : ℤ, r + 1 ∈ gen n (cyclicShift n A) ↔ r ∈ gen n A :=
  cyclicShift_translate_proof hk hkn hA

/-- Section 2.2: a configuration `X` generates a periodic set `gen n X` and is recovered as its
window starting at the supplied minimum `minZ X`. -/
theorem window_gen {X : Finset ℤ} (hk : 0 < k) (hX : IsConfig k n X) :
    IsPeriodicSet k n (gen n X) ∧ window n (gen n X) (minZ X) = X :=
  window_gen_proof hk hX

/-- Lemma 2.2(1), first part: for `a ∈ Z`, the diagram `λ(Z, a)` is upper triangular if and only
if `a mod n` is a global minimum of the height. -/
theorem lemma_2_2_1_upper (hk : 0 < k) (hkn : k < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z)
    {a : ℤ} (ha : a ∈ Z) :
    IsUpperTriangular k n (diagramAt n Z a) ↔ a % n ∈ minSet k n Z :=
  lemma_2_2_1_upper_proof hk hkn hZ ha

/-- Lemma 2.2(1), second part: the minima with lexicographically smallest diagram are
`a*(Z) + j o(Z)` for `0 ≤ j < n / o(Z)`, and `a*(Z) ∈ [0, o(Z) - 1]`. -/
theorem lemma_2_2_1_minLex (hk : 0 < k) (hkn : k < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z) :
    period Z ∣ n ∧ 0 ≤ aStar k n Z ∧ aStar k n Z < period Z ∧
      minLexSet k n Z =
        (Finset.range (n / period Z)).image fun j : ℕ => aStar k n Z + (j : ℤ) * period Z :=
  lemma_2_2_1_minLex_proof hk hkn hZ

/-- Lemma 2.2(1), third part: the windows `W(Z, a*(Z))` are the translates by `0 ≤ t < o(μ)` of the
minimal upper triangular diagrams `μ`, each obtained once. -/
theorem lemma_2_2_1_generators (hk : 0 < k) (hkn : k < n) :
    Set.BijOn (fun Z : Set ℤ => (diagramAt n Z (aStar k n Z), aStar k n Z))
      {Z | IsPeriodicSet k n Z}
      {q : Finset ℤ × ℤ | IsMinUpperTriangular k n q.1 ∧ 0 ≤ q.2 ∧ q.2 < period (gen n q.1)} :=
  lemma_2_2_1_generators_proof hk hkn

/-- Lemma 2.2(1): for `0 < n`, there are `binom(n, k)` periodic sets (matching generator indices
for `0 < k < n` via `lemma_2_2_1_generators`). -/
theorem lemma_2_2_1_card (hn : 0 < n) :
    {Z : Set ℤ | IsPeriodicSet k n Z}.ncard = n.choose k :=
  lemma_2_2_1_card_proof hn

/-- Lemma 2.2(2), first identity: moving the class of `p ∈ Z` to `q ∈ (p, p + n)`, `q ∉ Z`, lowers
the height by `n` on `[p + 1, q]` and does not change it on `[q + 1, p + n]`, relative to `p`. -/
theorem lemma_2_2_2_right (hkn : k < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z) {p q : ℤ}
    (hp : p ∈ Z) (hq : q ∉ Z) (hpq : p < q) (hqn : q < p + n) :
    IsPeriodicSet k n (exchange n Z p q) ∧ ∀ r, p + 1 ≤ r → r ≤ p + n →
      height k n (exchange n Z p q) r -
          (height k n (exchange n Z p q) p - height k n Z p) =
        if r ≤ q then height k n Z r - n else height k n Z r :=
  lemma_2_2_2_right_proof hkn hZ hp hq hpq hqn

/-- Lemma 2.2(2), second identity: moving the class of `q ∈ Z` to `p ∈ (q - n, q)`, `p ∉ Z`, raises
the height by `n` on `[p + 1, q]` and does not change it on `[q + 1, p + n]`, relative to `p`. -/
theorem lemma_2_2_2_left (hkn : k < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z) {p q : ℤ}
    (hq : q ∈ Z) (hp : p ∉ Z) (hpq : p < q) (hqn : q < p + n) :
    IsPeriodicSet k n (exchange n Z q p) ∧ ∀ r, p + 1 ≤ r → r ≤ p + n →
      height k n (exchange n Z q p) r -
          (height k n (exchange n Z q p) p - height k n Z p) =
        if r ≤ q then height k n Z r + n else height k n Z r :=
  lemma_2_2_2_left_proof hkn hZ hq hp hpq hqn

/-- Lemma 2.2(3), left shift. -/
theorem lemma_2_2_3_left {A B : Finset ℤ} {pA qA pB qB : ℤ} (hpA : pA ∈ A) (hqA : qA ∉ A)
    (hpB : pB ∈ B) (hqB : qB ∉ B) (hAB : LexLT A B) (h1 : qA < pA) (h2 : pB < pA)
    (h3 : qB < pA) :
    LexLT (insert qA (A.erase pA)) (insert qB (B.erase pB)) :=
  lemma_2_2_3_left_proof hpA hqA hpB hqB hAB h1 h2 h3

/-- Lemma 2.2(3), right shift. -/
theorem lemma_2_2_3_right {A B : Finset ℤ} {pA qA pB qB : ℤ} (hpA : pA ∈ A) (hqA : qA ∉ A)
    (hpB : pB ∈ B) (hqB : qB ∉ B) (hAB : A = B ∨ LexLT A B) (h1 : pB < qB) (h2 : qA < qB)
    (h3 : pA < qB) :
    LexLT (insert qA (A.erase pA)) (insert qB (B.erase pB)) :=
  lemma_2_2_3_right_proof hpA hqA hpB hqB hAB h1 h2 h3

/-! ## Section 2.3: the canonical reduction graph on the invariant box -/

/-- Section 2.3: every `k`-element subset of `[0, n - 1]` lies in the invariant box. -/
theorem diagram_inBox (hk : 0 < k) (hkn : k < n) {A : Finset ℤ} (hA : IsDiagram k n A) :
    InBox k n A :=
  diagram_inBox_proof hk hkn hA

/-- Section 2.3, the window property: if `X` lies in the box and `s ∈ Z_X ∩ [0, min X - 1]`, then
`s + n ∈ X`; and if `X` is HEAD, then `a*(Z_X) ≤ max X - n` and `max X ≥ n`. -/
theorem window_property (hk : 0 < k) (hkn : k < n) {X : Finset ℤ} (hX : InBox k n X) :
    (∀ s ∈ gen n X, 0 ≤ s → s < minZ X → s + n ∈ X) ∧
      (IsHead k n X → aStar k n (gen n X) ≤ maxZ X - n ∧ (n : ℤ) ≤ maxZ X) :=
  window_property_proof hk hkn hX

/-- Theorem 2.3(1): the invariant box is closed under all edges of the reduction graph. -/
theorem thm_2_3_1 (hk : 0 < k) (hkn : k < n) {X Y : Finset ℤ} (hX : InBox k n X)
    (hXY : Edge k n X Y) : InBox k n Y :=
  thm_2_3_1_proof hk hkn hX hXY

/-- Theorem 2.3(2) for HEAD edges: `L(Y) ⊆ L(X)`. -/
theorem thm_2_3_2_head (hk : 0 < k) (hkn : k < n) {X Y : Finset ℤ} (hX : InBox k n X)
    (hXY : HeadEdge k n X Y) : lowSet k n Y ⊆ lowSet k n X :=
  thm_2_3_2_head_proof hk hkn hX hXY

/-- Theorem 2.3(2) for TAIL edges: `L(Y) ∩ [0, min X - 1] ⊆ L(X)`. -/
theorem thm_2_3_2_tail (hk : 0 < k) (hkn : k < n) {X Y : Finset ℤ} (hX : InBox k n X)
    (hXY : TailEdge k n X Y) :
    (lowSet k n Y).filter (· < minZ X) ⊆ lowSet k n X :=
  thm_2_3_2_tail_proof hk hkn hX hXY

/-- Theorem 2.3(3): the Lyapunov triple strictly increases along every HEAD-to-HEAD edge. -/
theorem thm_2_3_3_edge (hk : 0 < k) (hkn : k < n) {H₁ H₂ : Finset ℤ} (h₁ : InBox k n H₁)
    (hE : HeadEdge k n H₁ H₂) (h₂ : IsHead k n H₂) :
    lyapunov k n H₁ < lyapunov k n H₂ :=
  thm_2_3_3_edge_proof hk hkn h₁ hE h₂

/-- Theorem 2.3(3): the Lyapunov triple strictly increases along every path
`H₁ → T₀ → ⋯ → T_r → H₂` from a HEAD vertex to a HEAD vertex through TAIL vertices. -/
theorem thm_2_3_3_path (hk : 0 < k) (hkn : k < n) {H₁ T H₂ : Finset ℤ} (h₁ : InBox k n H₁)
    (hE : HeadEdge k n H₁ T) (hT : Relation.TransGen (TailEdge k n) T H₂)
    (h₂ : IsHead k n H₂) :
    lyapunov k n H₁ < lyapunov k n H₂ :=
  thm_2_3_3_path_proof hk hkn h₁ hE hT h₂

/-- Theorem 2.3(4), combinatorial part: the box is finite, the reduction graph on it has no
directed cycle, and its sinks are exactly the BASE vertices. -/
theorem thm_2_3_4_dag (hk : 0 < k) (hkn : k < n) :
    {X | InBox k n X}.Finite ∧
      (∀ X, InBox k n X → ¬ Relation.TransGen (Edge k n) X X) ∧
      ∀ X, InBox k n X → ((∀ Y, ¬ Edge k n X Y) ↔ IsBase k n X) :=
  thm_2_3_4_dag_proof hk hkn

/-! ## Section 4: suffix preservation and period strict increase -/

/-- Section 4: the starting vertex `H₀ = W(Z₀, p)` is a HEAD vertex of the box, with
`min H₀ = p ≤ n - p` and `m(H₀) = 0`. -/
theorem startVertex_head (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀) :
    InBox k n (startVertex n Z₀) ∧ IsHead k n (startVertex n Z₀) ∧
      minZ (startVertex n Z₀) = period Z₀ ∧ (period Z₀ : ℤ) ≤ n - period Z₀ ∧
      lowMin k n (startVertex n Z₀) = 0 :=
  startVertex_head_proof hk hkn hZ

/-- Theorem 1.2(2)(a), from Lemma 4.1: every vertex reachable from `H₀` contains
`Z₀ ∩ [c_max, n - 1]`, its periodic set has no global minimum in `(c_max, n - 1]`, and the part in
`[c_max, n - 1]` does not decrease along an edge. -/
theorem lemma_4_1 (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀)
    {X : Finset ℤ} (hX : Reaches k n (startVertex n Z₀) X) :
    minZ X ≤ cMax k n Z₀ ∧
      (∀ r ∈ Z₀, cMax k n Z₀ ≤ r → r < n → r ∈ X) ∧
      (∀ r ∈ minSet k n (gen n X), r ≤ cMax k n Z₀) ∧
      ∀ Y, Edge k n X Y → ∀ r ∈ X, cMax k n Z₀ ≤ r → r < n → r ∈ Y :=
  lemma_4_1_proof hk hkn hZ hX

/-- Proposition 4.2 = Theorem 1.2(2)(b)(i): if `c_max = n - p`, every vertex `X` reachable from
`H₀` satisfies `min X ≤ n - p`, `a*(Z_X) ≤ n - p` and `X ⊇ Z₀ ∩ [n - p, n - 1]`, and
`o(Z_X) > p` unless `Z_X = Z₀`. -/
theorem prop_4_2 (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀)
    (hc : cMax k n Z₀ = n - period Z₀) {X : Finset ℤ}
    (hX : Reaches k n (startVertex n Z₀) X) :
    minZ X ≤ n - period Z₀ ∧ aStar k n (gen n X) ≤ n - period Z₀ ∧
      (∀ r ∈ Z₀, (n : ℤ) - period Z₀ ≤ r → r < n → r ∈ X) ∧
      (gen n X ≠ Z₀ → period Z₀ < period (gen n X)) :=
  prop_4_2_proof hk hkn hZ hc hX

/-- Theorem 1.2(2)(b)(ii), from Proposition 4.3: the conclusions of Proposition 4.2 hold under the
extremal-block hypothesis. -/
theorem prop_4_3 (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀)
    (hb : ExtremalBlock k n Z₀) {X : Finset ℤ}
    (hX : Reaches k n (startVertex n Z₀) X) :
    minZ X ≤ n - period Z₀ ∧ aStar k n (gen n X) ≤ n - period Z₀ ∧
      (∀ r ∈ Z₀, (n : ℤ) - period Z₀ ≤ r → r < n → r ∈ X) ∧
      (gen n X ≠ Z₀ → period Z₀ < period (gen n X)) :=
  prop_4_3_proof hk hkn hZ hb hX

/-- Lemma 4.1 in full: `H₀ ∈ 𝒥(Z₀)`; for every `X ∈ 𝒥(Z₀)` the height of `Z_X` on `(c_max, n - 1]` is
larger than at `c_max`, so `M(Z_X)` does not meet `(c_max, n - 1]` and `a*(Z_X) ≤ c_max`; and `𝒥(Z₀)`
is closed under edges, along which the part in `[c_max, n - 1]` does not decrease. -/
theorem lemma_4_1_invariant (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀) :
    startVertex n Z₀ ∈ suffixSet k n Z₀ ∧ ∀ X ∈ suffixSet k n Z₀,
      (∀ r, cMax k n Z₀ < r → r < n →
        height k n (gen n X) (cMax k n Z₀) < height k n (gen n X) r) ∧
      (∀ r ∈ minSet k n (gen n X), r ≤ cMax k n Z₀) ∧
      aStar k n (gen n X) ≤ cMax k n Z₀ ∧
      ∀ Y, Edge k n X Y → Y ∈ suffixSet k n Z₀ ∧
        ∀ r ∈ X, cMax k n Z₀ ≤ r → r < n → r ∈ Y :=
  lemma_4_1_invariant_proof hk hkn hZ

/-- Proposition 4.3 in full, under the extremal-block hypothesis: `H₀ ∈ 𝒥_p(Z₀)`, and for every
`X ∈ 𝒥_p(Z₀)` one has `a*(Z_X) ≤ n - p`, every edge from `X` stays in `𝒥_p(Z₀)`, and `o(Z_X) > p`
unless `Z_X = Z₀`. -/
theorem prop_4_3_invariant (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀)
    (hb : ExtremalBlock k n Z₀) :
    startVertex n Z₀ ∈ blockSet k n Z₀ ∧ ∀ X ∈ blockSet k n Z₀,
      aStar k n (gen n X) ≤ n - period Z₀ ∧
      (∀ Y, Edge k n X Y → Y ∈ blockSet k n Z₀) ∧
      (gen n X ≠ Z₀ → period Z₀ < period (gen n X)) :=
  prop_4_3_invariant_proof hk hkn hZ hb

/-- Proposition 4.4 = Theorem 1.2(3): for every `(k, n)` and every short diagram, a BASE vertex
`B ≠ W(Z₀, 0)` with `a*(Z_B) = 0` reachable from `H₀` is lexicographically larger than the
starting diagram. -/
theorem prop_4_4 (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀)
    {B : Finset ℤ} (hB : Reaches k n (startVertex n Z₀) B) (hbase : IsBase k n B)
    (h0 : aStar k n (gen n B) = 0) :
    B = window n Z₀ 0 ∨ LexLT (window n Z₀ 0) B :=
  prop_4_4_proof hk hkn hZ hB hbase h0

/-! ## Section 5: the covered families -/

/-- Lemma 5.1: in every covered family, each short diagram satisfies the hypothesis of
Proposition 4.2 or of Proposition 4.3. -/
theorem lemma_5_1 (hk : 0 < k) (hkn : k < n) (hc : Covered k n) {Z₀ : Set ℤ}
    (hZ : IsShort k n Z₀) :
    cMax k n Z₀ = n - period Z₀ ∨ ExtremalBlock k n Z₀ :=
  lemma_5_1_proof hk hkn hc hZ

/-- The combinatorial core of the proof of Theorem 1.1(2): in a covered family, a BASE vertex
reachable from `H₀` is the starting diagram itself, or its periodic set has full period `n`, or it
is short of strictly larger period `q`, and then `p + q < n`. -/
theorem thm_1_1_base_trichotomy (hk : 0 < k) (hkn : k < n) (hc : Covered k n) {Z₀ : Set ℤ}
    (hZ : IsShort k n Z₀) {B : Finset ℤ} (hB : Reaches k n (startVertex n Z₀) B)
    (hbase : IsBase k n B) :
    B = window n Z₀ 0 ∨ period (gen n B) = n ∨
      (period Z₀ < period (gen n B) ∧ period (gen n B) < n ∧
        period Z₀ + period (gen n B) < n) :=
  thm_1_1_base_trichotomy_proof hk hkn hc hZ hB hbase

/-! ## Lemma 3.0: the weight argument -/

/-- Lemma 3.0, combinatorial part: if a weight `β` satisfies the necessary Weyl inequalities (3.0)
and Borel-Weil-Bott nonsingularity/inversion conditions (`IsBottWeight`) for two minimal upper
triangular diagrams `λ`, `μ` at `0 < t < n`, then `λ = μ`, `o(λ) ∣ t` and `n * r = k * t * (n - k)`. -/
theorem lemma_3_0 (hk : 0 < k) (hkn : k < n) {A B : Finset ℤ}
    (hA : IsMinUpperTriangular k n A) (hB : IsMinUpperTriangular k n B) {t r : ℤ}
    (ht0 : 0 < t) (htn : t < n) {β : Fin k → ℤ} (hβ : IsBottWeight k n A B t β r) :
    A = B ∧ (period (gen n A) : ℤ) ∣ t ∧ (n : ℤ) * r = k * t * ((n : ℤ) - k) :=
  lemma_3_0_proof hk hkn hA hB ht0 htn hβ

/-- The length of the residual collection: the number of pairs `(μ, i)` with `μ` short and
`0 ≤ i < o(μ)` is `R_{k,n} = - ∑_{d ∣ gcd(k,n), d > 1} μ(d) binom(n/d, k/d)`. -/
theorem residual_length (hk : 0 < k) (hkn : k < n) :
    ((residualIndex k n).ncard : ℤ) =
      - ∑ d ∈ (Nat.gcd k n).divisors.erase 1,
          ArithmeticFunction.moebius d * ((n / d).choose (k / d) : ℤ) :=
  residual_length_proof hk hkn

/-! ## The derived category: fullness -/

section Derived

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C] [IsTriangulated C]
  {E : Finset ℤ → C}

/-- Theorem 1.1(1) = Theorem 2.3(4): Fonarev's minimal Lefschetz collection generates the whole
category, for all `1 ≤ k < n`. -/
theorem thm_1_1_fullness (hk : 0 < k) (hkn : k < n) (hS : StaircaseInput k n E)
    (hK : KapranovGeneration k n E) (X : C) : hull (lefschetzGenerators k n E) X :=
  thm_1_1_fullness_proof hk hkn hS hK X

/-- Theorem 1.1(1): the phantom category `𝒞_{k,n} = 𝒜^⊥` is zero. -/
theorem thm_1_1_phantom (hk : 0 < k) (hkn : k < n) (hS : StaircaseInput k n E)
    (hK : KapranovGeneration k n E) (Y : C)
    (hY : ∀ X, lefschetzGenerators k n E X → ExtVanish X Y) : IsZero Y :=
  thm_1_1_phantom_proof hk hkn hS hK Y hY

/-! ## Section 3: vanishing, residual objects and the categorical reduction -/

/-- Lemma 3.0: for minimal upper triangular `λ`, `μ` and `0 < t < n`, a nonzero class in
`Ext^r(Σ^λ U^*(s + t), Σ^μ U^*(s))` forces `λ = μ`, `o(λ) ∣ t` and `n * r = k * t * (n - k)`. -/
theorem lemma_3_0_ext (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    {L M : Finset ℤ} (hL : IsMinUpperTriangular k n L) (hM : IsMinUpperTriangular k n M)
    {s t r : ℤ} (ht0 : 0 < t) (htn : t < n)
    (f : E (translate L (s + t)) ⟶ (E (translate M s))⟦r⟧) (hf : f ≠ 0) :
    L = M ∧ (period (gen n L) : ℤ) ∣ t ∧ (n : ℤ) * r = k * t * ((n : ℤ) - k) :=
  lemma_3_0_ext_proof hk hkn hB hL hM ht0 htn f hf

/-- Section 3.1: if the Short Diagrams Conjecture holds for `ν`, then for every `0 ≤ j < o(ν)` there
is an object `F_ν^j` in the two triangles (3.1) and (3.2). -/
theorem residual_object_exists {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] (hk : 0 < k) (hkn : k < n)
    (hB : BorelWeilBottInput k n E) (hD : ShortExtInput k n E 𝕜) {Θ : ℤ → C ⥤ C}
    [∀ t, (Θ t).CommShift ℤ] (hΘ : TwistInput E Θ) {N : Finset ℤ} (hN : IsShortDiagram k n N)
    (hc : ShortDiagramsProperty k n E N) {j : ℤ} (hj0 : 0 ≤ j) (hj : j < period (gen n N)) :
    ∃ F : C, IsResidualObject k n E N j F :=
  residual_object_exists_proof hk hkn hB hD hΘ hN hc hj0 hj

/-- Proposition 3.1(1): the objects `F_ν^j` lie in the residual category. -/
theorem prop_3_1_residual (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    {N : Finset ℤ} (hN : IsShortDiagram k n N) {j : ℤ} (hj0 : 0 ≤ j)
    (hj : j < period (gen n N)) {F : C} (hF : IsResidualObject k n E N j F) :
    residualCategory k n E F :=
  prop_3_1_residual_proof hk hkn hB hN hj0 hj hF

/-- Proposition 3.1(2), first part: the objects `F_ν^j` are exceptional. -/
theorem prop_3_1_exceptional {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] (hk : 0 < k) (hkn : k < n)
    (hB : BorelWeilBottInput k n E) (hV : KapranovVanishing k n E)
    (hE : KapranovExceptional k n E 𝕜) {N : Finset ℤ} (hN : IsShortDiagram k n N) {j : ℤ}
    (hj0 : 0 ≤ j) (hj : j < period (gen n N)) {F : C} (hF : IsResidualObject k n E N j F) :
    IsExceptional 𝕜 F :=
  prop_3_1_exceptional_proof hk hkn hB hV hE hN hj0 hj hF

/-- Proposition 3.1(2), second part: the objects `F_ν^j` are completely orthogonal. -/
theorem prop_3_1_orthogonal (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    {N₁ N₂ : Finset ℤ} (hN₁ : IsShortDiagram k n N₁) (hN₂ : IsShortDiagram k n N₂) {j₁ j₂ : ℤ}
    (h₁0 : 0 ≤ j₁) (h₁ : j₁ < period (gen n N₁)) (h₂0 : 0 ≤ j₂) (h₂ : j₂ < period (gen n N₂))
    (hne : (N₁, j₁) ≠ (N₂, j₂)) {F₁ F₂ : C} (hF₁ : IsResidualObject k n E N₁ j₁ F₁)
    (hF₂ : IsResidualObject k n E N₂ j₂ F₂) : ExtVanish F₁ F₂ :=
  prop_3_1_orthogonal_proof hk hkn hB hN₁ hN₂ h₁0 h₁ h₂0 h₂ hne hF₁ hF₂

/-- Proposition 3.1(3): `Σ^ν U^*(j)` lies in the subcategory generated by `F_ν^j` and `ℜ`. -/
theorem prop_3_1_generates (hkn : k < n) {N : Finset ℤ} (hN : IsShortDiagram k n N) {j : ℤ}
    (hj0 : 0 ≤ j) (hj : j < period (gen n N)) {F : C} (hF : IsResidualObject k n E N j F) :
    hull (fun Y => Y = F ∨ rectangularGenerators k n E Y) (E (translate N j)) :=
  prop_3_1_generates_proof hkn hN hj0 hj hF

/-- Proposition 3.2(1): `Ext^•(Σ^μ U^*, F_ν^j) = 0` for short `ν ≠ μ`. -/
theorem prop_3_2_first (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    {M N : Finset ℤ} (hM : IsShortDiagram k n M) (hN : IsShortDiagram k n N) (hne : N ≠ M)
    {j : ℤ} (hj0 : 0 ≤ j) (hj : j < period (gen n N)) {F : C}
    (hF : IsResidualObject k n E N j F) : ExtVanish (E M) F :=
  prop_3_2_first_proof hk hkn hB hM hN hne hj0 hj hF

/-- Proposition 3.2(2): for distinct short diagrams `μ` and `ν` (`ν ≠ μ`) with `p = o(μ)`,
`q = o(ν)`, and `0 ≤ j < q`, `Ext^•(Σ^μ U^*(p), F_ν^j) = 0` if `j ≥ 1`, or `p + q < n`, or
`ν ⊄ μ`. -/
theorem prop_3_2_second (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    (hV : KapranovVanishing k n E) (hSerre : SerreInput k n E) {M N : Finset ℤ}
    (hM : IsShortDiagram k n M) (hN : IsShortDiagram k n N) (hne : N ≠ M) {j : ℤ} (hj0 : 0 ≤ j)
    (hj : j < period (gen n N))
    (hcase : 1 ≤ j ∨ period (gen n M) + period (gen n N) < n ∨ ¬ Contained k N M) {F : C}
    (hF : IsResidualObject k n E N j F) :
    ExtVanish (E (translate M (period (gen n M)))) F :=
  prop_3_2_second_proof hk hkn hB hV hSerre hM hN hne hj0 hj hcase hF

/-- Theorem 1.2(1) = Proposition 3.3, the categorical reduction: let `P` be a set of pairs `(ν, j)`
with `ν ≠ μ` short and already satisfying the Short Diagrams Conjecture, `0 ≤ j < o(ν)`, and
`j ≥ 1`, or `o(μ) + o(ν) < n`, or `ν ⊄ μ`. If `Σ^μ U^*(o(μ))` is generated by `Σ^μ U^*`, `ℜ` and the
`Σ^ν U^*(j)` with `(ν, j) ∈ P`, then the conjecture holds for `μ`. -/
theorem thm_1_2_1 {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] (hk : 0 < k) (hkn : k < n)
    (hB : BorelWeilBottInput k n E) (hV : KapranovVanishing k n E)
    (hE : KapranovExceptional k n E 𝕜) (hD : ShortExtInput k n E 𝕜) (hSerre : SerreInput k n E)
    {Θ : ℤ → C ⥤ C} [∀ t, (Θ t).CommShift ℤ] (hΘ : TwistInput E Θ) {M : Finset ℤ}
    (hM : IsShortDiagram k n M) (P : Set (Finset ℤ × ℤ))
    (hP : ∀ q ∈ P, IsShortDiagram k n q.1 ∧ q.1 ≠ M ∧ ShortDiagramsProperty k n E q.1 ∧
      0 ≤ q.2 ∧ q.2 < period (gen n q.1) ∧
      (1 ≤ q.2 ∨ period (gen n M) + period (gen n q.1) < n ∨ ¬ Contained k q.1 M))
    (hgen : hull (fun Y => Y = E M ∨ rectangularGenerators k n E Y ∨
      ∃ q ∈ P, Y = E (translate q.1 q.2)) (E (translate M (period (gen n M))))) :
    ShortDiagramsProperty k n E M :=
  thm_1_2_1_proof hk hkn hB hV hE hD hSerre hΘ hM P hP hgen

/-! ## The main theorem -/

/-- Corollary 1.3, for one short diagram of an arbitrary Grassmannian: if `μ` and all short diagrams
of strictly larger period satisfy `c_max = n - p` or the extremal-block hypothesis, then the Short
Diagrams Conjecture holds for `μ`. -/
theorem cor_1_3 {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] (hk : 0 < k) (hkn : k < n)
    (hS : StaircaseInput k n E) (hB : BorelWeilBottInput k n E) (hV : KapranovVanishing k n E)
    (hE : KapranovExceptional k n E 𝕜) (hD : ShortExtInput k n E 𝕜)
    {Θ : ℤ → C ⥤ C} [∀ t, (Θ t).CommShift ℤ] (hΘ : TwistInput E Θ) {M : Finset ℤ}
    (hM : IsShortDiagram k n M)
    (hyp : ∀ N, IsShortDiagram k n N → (N = M ∨ period (gen n M) < period (gen n N)) →
      cMax k n (gen n N) = n - period (gen n N) ∨ ExtremalBlock k n (gen n N)) :
    ShortDiagramsProperty k n E M :=
  cor_1_3_proof hk hkn hS hB hV hE hD hΘ hM hyp

/-- Theorem 1.1(2), first part: in every covered family the Short Diagrams Conjecture holds for every
short diagram. -/
theorem thm_1_1_short_diagrams {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] (hk : 0 < k) (hkn : k < n)
    (hc : Covered k n) (hS : StaircaseInput k n E) (hB : BorelWeilBottInput k n E)
    (hV : KapranovVanishing k n E) (hE : KapranovExceptional k n E 𝕜)
    (hD : ShortExtInput k n E 𝕜) {Θ : ℤ → C ⥤ C} [∀ t, (Θ t).CommShift ℤ]
    (hΘ : TwistInput E Θ) {M : Finset ℤ} (hM : IsShortDiagram k n M) :
    ShortDiagramsProperty k n E M :=
  thm_1_1_short_diagrams_proof hk hkn hc hS hB hV hE hD hΘ hM

/-- Theorem 1.1(2), second part: in every covered family the residual category is generated by a
completely orthogonal exceptional collection `F_μ^i`, indexed by the short diagrams `μ` and
`0 ≤ i < o(μ)`. Its length is computed in `residual_length`. -/
theorem thm_1_1_residual {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] (hk : 0 < k) (hkn : k < n)
    (hc : Covered k n) (hS : StaircaseInput k n E) (hK : KapranovGeneration k n E)
    (hB : BorelWeilBottInput k n E) (hV : KapranovVanishing k n E)
    (hE : KapranovExceptional k n E 𝕜) (hD : ShortExtInput k n E 𝕜) {Θ : ℤ → C ⥤ C}
    [∀ t, (Θ t).CommShift ℤ] (hΘ : TwistInput E Θ) :
    ∃ F : residualIndex k n → C,
      (∀ q, IsResidualObject k n E q.1.1 q.1.2 (F q)) ∧
      (∀ q, IsExceptional 𝕜 (F q)) ∧
      (∀ q q', q ≠ q' → ExtVanish (F q) (F q')) ∧
      ∀ Y : C, residualCategory k n E Y ↔ hull (fun X => ∃ q, X = F q) Y :=
  thm_1_1_residual_proof hk hkn hc hS hK hB hV hE hD hΘ

/-- Theorem 1.1(2), third part: in every covered family the residual category has a trivial Serre
functor (`HasTrivialSerreFunctor`: natural `𝕜`-linear isomorphisms
`(X ⟶ Y) ≃ₗ[𝕜] Module.Dual 𝕜 (Y ⟶ X)` on `residualCategory`). -/
theorem thm_1_1_serre {𝕜 : Type w} [Field 𝕜] [Linear 𝕜 C] [∀ m : ℤ, (shiftFunctor C m).Linear 𝕜]
    (hk : 0 < k) (hkn : k < n) (hc : Covered k n) (hS : StaircaseInput k n E)
    (hK : KapranovGeneration k n E) (hB : BorelWeilBottInput k n E) (hV : KapranovVanishing k n E)
    (hE : KapranovExceptional k n E 𝕜) (hD : ShortExtInput k n E 𝕜) {Θ : ℤ → C ⥤ C}
    [∀ t, (Θ t).CommShift ℤ] (hΘ : TwistInput E Θ) :
    HasTrivialSerreFunctor 𝕜 (residualCategory k n E) :=
  thm_1_1_serre_proof hk hkn hc hS hK hB hV hE hD hΘ

/-- Theorem 1.1(2), fourth part, first case (objectwise): left mutation `L_𝔞(F(1))` sends a residual
object `F_ν^j` to `F_ν^{j+1}` for `0 ≤ j < o(ν) - 1`. -/
theorem polarization_step (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    {Θ : ℤ → C ⥤ C} [∀ t, (Θ t).CommShift ℤ] (hΘ : TwistInput E Θ) {N : Finset ℤ}
    (hN : IsShortDiagram k n N) {j : ℤ} (hj0 : 0 ≤ j) (hj : j + 1 < period (gen n N)) {F F' : C}
    (hF : IsResidualObject k n E N j F) (hF' : IsResidualObject k n E N (j + 1) F') :
    IsLeftMutation k n E ((Θ 1).obj F) F' :=
  polarization_step_proof hk hkn hB hΘ hN hj0 hj hF hF'

/-- Theorem 1.1(2), fourth part, second case (objectwise): left mutation `L_𝔞(F(1))` sends a last
residual object `F_ν^{o(ν)-1}` to `F_ν^0[k(n-k)/d]`, where `d = n / o(ν)`. -/
theorem polarization_wrap (hk : 0 < k) (hkn : k < n) (hB : BorelWeilBottInput k n E)
    {Θ : ℤ → C ⥤ C} [∀ t, (Θ t).CommShift ℤ] (hΘ : TwistInput E Θ) {N : Finset ℤ}
    (hN : IsShortDiagram k n N) {F F' : C}
    (hF : IsResidualObject k n E N ((period (gen n N) : ℤ) - 1) F)
    (hF' : IsResidualObject k n E N 0 F') :
    IsLeftMutation k n E ((Θ 1).obj F) (F'⟦(extDegree k n N : ℤ)⟧) :=
  polarization_wrap_proof hk hkn hB hΘ hN hF hF'

end Derived

end ResidualGrassmannian
