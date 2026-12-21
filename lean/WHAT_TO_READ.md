# What to read

This folder formalizes in Lean 4, with Lean's mathematical library Mathlib (`v4.35.0`), `48` signed Lean declarations for *Fonarev's (2013) Fullness Conjecture Proved for Every Grassmannian* (`v2`, Zenodo DOI `10.5281/zenodo.25459081`, Concept DOI `10.5281/zenodo.25337137`). Every declaration in the proof library and `RegistrySolution.lean` uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The published facts taken as given are explicit hypotheses of the theorems that use them, listed below; no result is assumed as an axiom. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps every claim of the `v2` manuscript to its theorem, or states why it is not formalized.

All library statements are in [ResidualGrassmannian/Paper/Statements.lean](ResidualGrassmannian/Paper/Statements.lean), paired with a standalone Mathlib-only [RegistryChallenge.lean](RegistryChallenge.lean) and a [RegistrySolution.lean](RegistrySolution.lean) importing the published `ResidualGrassmannian` proof library privately. The definitions they use are in [ResidualGrassmannian/Defs](ResidualGrassmannian/Defs):

- `Periodic.lean`: `n`-periodic sets, windows, heights, global minima, the distinguished minimum `a*`, and Young diagrams as shifted subsets of `[0, n - 1]`.
- `Graph.lean`: the canonical reduction graph, the invariant box, the Lyapunov triple, short diagrams, the extremal-block hypothesis and the covered families `Covered k n`.
- `InvariantSets.lean`: the sets `𝒥(Z₀)` and `𝒥_p(Z₀)` of Section 4.
- `Derived.lean`: generated subcategories, `extDegree` (exact natural division for `0 < k < n` and any diagram `A`, since `n / period (gen n A) ∣ Nat.gcd k n` by `length_index_dvd`), `IsBottWeight`, the two conjectures of Kuznetsov and Smirnov, residual objects, and the `8` published inputs.

## The setting for the derived category

Mathlib `v4.35.0` has no derived category of coherent sheaves on a Grassmannian. The `17` categorical declarations in `section Derived` (`1` unconditional `prop_3_1_generates` + `16` conditional) are therefore stated for an abstract preadditive triangulated category `C`, together with a family of objects `E : Finset ℤ → C` indexed by all finite subsets of `ℤ` (and `TwistInput.obj` quantifies over all `X : Finset ℤ`). Among the `16` conditional declarations, `7` assume `[Field 𝕜] [Linear 𝕜 C]` (`residual_object_exists`, `prop_3_1_exceptional`, `thm_1_2_1`, `cor_1_3`, `thm_1_1_short_diagrams`, `thm_1_1_residual`, and `thm_1_1_serre`, with `thm_1_1_serre` additionally assuming `[∀ m : ℤ, (shiftFunctor C m).Linear 𝕜]`) and `9` require only a preadditive triangulated category `C`; across all `17` declarations in `section Derived` (including unconditional `prop_3_1_generates`), `7` require field linearity and `10` do not.

In the intended external geometric interpretation, `C = D^b(Gr(k, n))` over an algebraically closed field of characteristic zero, and on configurations `X` with `k` elements and span less than `n` (`IsConfig k n X`), the intended `E X` is the equivariant Schur bundle `Σ^{α(X - min X)} U^*(min X)` (outside that configuration domain the geometric interpretation can take zero, since translation preserves cardinality and span and twists preserve zero). That `D^b(Gr(k, n))` satisfies the `8` published inputs jointly is external and is not formalized in Lean.

## What is proved

With no hypothesis beyond `1 ≤ k < n` and those in the statement (`31` combinatorial, weight, and counting declarations plus `1` unconditional categorical declaration `prop_3_1_generates` = `32` unconditional declarations):

- Section 2: the description of upper triangular and minimal diagrams by global minima of the height (Lemma 2.2), the count `binom(n, k)` of periodic sets / generator indices (distinct from distinct objects of an arbitrary `E`), closure of the invariant box under the reduction rule, `lowSet` monotonicity along `HEAD` edges (`L(Y) ⊆ L(X)`) and restricted below `min X` along `TAIL` edges (`L(Y) ∩ [0, min X - 1] ⊆ L(X)`), strict increase of the Lyapunov triple between successive `HEAD` vertices (directly or through `TAIL` vertices), and finiteness and acyclicity of the reduction graph, whose sinks are the BASE vertices (Theorem 2.3(1)–(3) and the combinatorial part of (4)).
- Lemma 3.0, the weight argument: necessary Weyl inequalities (equation (3.0), `v2` Section 3) and Borel–Weil–Bott nonsingularity/inversion conditions (`IsBottWeight`) for minimal upper triangular diagrams at a twist `0 < t < n` force `λ = μ`, `o(λ) ∣ t` and `n * r = k * t * (n - k)`. (`IsBottWeight` states necessary conditions only and does not by itself realize a tensor constituent.)
- Section 4 in full: starting vertex (`startVertex_head`), suffix preservation on reachable vertices (`lemma_4_1`) and on the full invariant set `suffixSet` (`lemma_4_1_invariant`), period strict increase on reachable vertices when `c_max = n - p` (`prop_4_2`) or under `ExtremalBlock` (`prop_4_3`), and on the full `blockSet` under `ExtremalBlock` (`prop_4_3_invariant`), whenever the periodic set differs from `Z₀` (`gen n X ≠ Z₀`, since `H₀` itself generates `Z₀`), and lexicographic dominance for reachable BASE vertices at `a* = 0` allowing equality with the starting diagram (`prop_4_4`).
- Lemma 5.1 for all covered families (`Covered k n`: `gcd(k, n)` prime or `1`, `min(k, n - k) ∈ {1, 2, 3, 4, 5, 6, 7, 9}`, or `n ≤ 19`), and the resulting trichotomy of reachable BASE vertices (`thm_1_1_base_trichotomy`).
- The length `R_{k,n} = -∑_{d ∣ gcd(k,n), d > 1} μ(d) binom(n/d, k/d)` of the residual collection (`residual_length`), proved on the exact same `residualIndex k n` used by `thm_1_1_residual`.
- Proposition 3.1(3) (`prop_3_1_generates`): for `k < n`, `IsShortDiagram k n N`, `0 ≤ j < period (gen n N)`, and any residual object `F` satisfying `IsResidualObject k n E N j F`, `E (translate N j)` lies in the subcategory generated by `F` and `ℜ`, using no named external input.

A residual object `F_μ^i` is, in Lean, any object satisfying both existential distinguished-triangle conditions `(3.1)` and `(3.2)` (`IsResidualObject`). In a `𝕜`-linear triangulated category, given `BorelWeilBottInput`, `ShortExtInput`, `TwistInput`, and `ShortDiagramsProperty` for a short diagram `μ`, such an object exists for every `0 ≤ i < o(μ)` (`residual_object_exists`); the cone in the paper is one of them, and the Proposition 3.1 / 3.2 / polarization theorems hold for every choice of `IsResidualObject` witness(es) at admissible short-diagram indices (`0 ≤ j < o(ν)`) under each theorem's own remaining hypotheses (including the relevant external inputs, distinctness, the Proposition 3.2(2) alternatives, or adjacent/wrap indices as appropriate). Uniqueness of `F_μ^i` up to isomorphism is not formalized as a Lean lemma.

Given subsets of the `8` explicit published inputs listed in the next section (`16` conditional declarations):

- Theorem 1.1(1) (`thm_1_1_fullness`, `thm_1_1_phantom`): the minimal Lefschetz collection generates the category and the phantom category is zero, for all `1 ≤ k < n`. This uses **only** `StaircaseInput` and `KapranovGeneration` (not `KapranovVanishing` or `KapranovExceptional`).
- Lemma 3.0 for Ext groups (`lemma_3_0_ext`), residual object existence given a resolved short diagram satisfying `ShortDiagramsProperty` (`residual_object_exists`), Proposition 3.1(1)–(2) (without admissibility), Proposition 3.2(1)–(2) (for distinct short diagrams `ν ≠ μ` with `0 ≤ j < o(ν)` and, in part (2), the three alternatives `j ≥ 1`, `o(μ) + o(ν) < n`, or `ν ⊄ μ`), and Theorem 1.2(1) (`thm_1_2_1`).
- Corollary 1.3 (`cor_1_3`): directly proves `ShortDiagramsProperty` for a single short diagram `μ` of an arbitrary Grassmannian when `μ` and every short diagram of strictly larger period satisfy `c_max = n - p` or `ExtremalBlock`; the orthogonal exceptional subcollection and objectwise cyclic left-mutation clauses follow from `residual_object_exists`, `prop_3_1_*`, and `polarization_step`/`polarization_wrap`, while the objectwise Serre clause outside the covered families is excluded.
- Theorem 1.1(2), for the covered families `Covered k n`: the Short Diagrams Conjecture (`thm_1_1_short_diagrams`); generation of the residual category by a completely orthogonal exceptional collection `F_μ^i` indexed by `residualIndex k n` (`thm_1_1_residual`, paired with the unconditional count `residual_length`); triviality of its Serre functor (`thm_1_1_serre`, natural `𝕜`-linear isomorphisms `(X ⟶ Y) ≃ₗ[𝕜] Module.Dual 𝕜 (Y ⟶ X)`); and the objectwise left-mutation polarization (`polarization_step` sending `F_ν^j` to `F_ν^{j+1}`, and `polarization_wrap` sending `F_ν^{o(ν)-1}` to `F_ν^0[k(n-k)/d]`; no global polarization endofunctor is constructed).

## What is taken as given

Each input is a definition in the section "Published inputs" of `Defs/Derived.lean` (and `RegistryChallenge.lean`).

1. `StaircaseInput`: staircase complexes (A. V. Fonarev, *Minimal Lefschetz decompositions of the derived categories for Grassmannians*, Izv. Math. 77 (2013), Proposition 5.3, DOI `10.4213/im7930`; A. Kuznetsov and M. Smirnov, *On residual categories for Grassmannians*, Proc. Lond. Math. Soc. 120 (2020), Proposition 4.10, DOI `10.1112/plms.12294`; A. V. Fonarev, *Derived categories of Grassmannians: a survey*, Russian Math. Surveys 79 (2024), Proposition 2.11, DOI `10.4213/rm10188e`), stated in Lean on the individual objects `E (insert v S)` for every missing interior `v ∈ (M - n, M) \ S`: an iso-closed triangulated subcategory containing every individual `E (insert v S)` contains `E (insert M S)` if and only if it contains `E (insert (M - n) S)` (the exterior-power multiplicities of the geometric complex follow by finite sums, with no summand-closure hypothesis).
2. `KapranovGeneration`, `KapranovVanishing`, `KapranovExceptional`: Kapranov's theorem that the bundles `Σ^λ U^*` form a full exceptional collection (M. M. Kapranov, *On the derived categories of coherent sheaves on some homogeneous spaces*, Invent. Math. 92 (1988), 479–508, DOI `10.1007/BF01393744`).
3. `BorelWeilBottInput`: necessary weight and degree data (`IsBottWeight`) from the Littlewood–Richardson rule with Weyl's inequalities (W. Fulton, *Eigenvalues, invariant factors, highest weights, and Schubert calculus*, Bull. Amer. Math. Soc. 37 (2000), 209–249, DOI `10.1090/S0273-0979-00-00865-X`) and the Borel–Weil–Bott theorem on `Gr(k, n)` (Fonarev 2013, Section 2.2).
4. `ShortExtInput`: `Ext^{k(n-k)/d}(Σ^μ U^*(s + p), Σ^μ U^*(s))` is one-dimensional for a short diagram `μ` of period `p = n / d` (Fonarev 2013, Lemma 5.1; Kuznetsov and Smirnov 2020, Section 4.1).
5. `SerreInput`: the one-way total `Ext`-vanishing consequence of geometric Serre duality on `Gr(k, n)` (canonical bundle `O(-n)`) for twists differing by `n`: `ExtVanish (E (translate B s)) (E (translate A s)) → ExtVanish (E (translate A (s + n))) (E (translate B s))` (supplying neither dual vector-space isomorphisms nor degree reversal). Used **only** in `prop_3_2_second` and `thm_1_2_1` (not in `thm_1_1_*` or `cor_1_3`).
6. `TwistInput`: for each `t : ℤ`, a full triangulated functor `Θ t` equipped with `[∀ t, (Θ t).CommShift ℤ]` and a nonempty objectwise isomorphism `(Θ t).obj (E X) ≅ E (translate X t)` for every `X : Finset ℤ` (no functorial group law is required in the record).

## Where the Lean proofs differ from the printed ones

- Decompositions: the triangles used in Section 3 are constructed directly inside generated subcategories, from the vanishing of Ext groups, without admissibility or mutations.
- Complete orthogonality of the residual objects is proved for both orders of the indices, and generation of the residual category, triviality of the Serre functor, and the objectwise left-mutation polarization are proved directly in Lean rather than quoted from Kuznetsov and Smirnov.
- Lemma 3.0: the comparison of infinite words is replaced by four inequalities between integers written in base two.
- Proposition 4.3: the two divisibility cases are treated together.
- Theorem 1.2(1): the last step shows directly that the object `C_μ` has no Ext to `Σ^μ U^*(-p)`, so the extra generator `Σ^μ U^*(-p)` drops out; no two cones are compared.

## Not formalized (five exclusions)

1. The staircase complexes as exact sequences of vector bundles (Proposition 2.1).
2. The admissibility statement in Proposition 3.1(2).
3. The Grothendieck group `K_0` and the derived equivalence `ℛ_{k,n} ≃ D^b(k^{R_{k,n}})`.
4. The objectwise Serre functor clause of Corollary 1.3 outside the covered families `Covered k n`.
5. The worked examples, graph counts, and computer search of Remark 1.4 and Section 6.

## How the release was checked

`scripts/check.sh` (see [README.md](README.md)) builds the proof library and `RegistrySolution`, checks the hashes of the frozen statement files, scans the sources (allowing intentional open proofs only in `RegistryChallenge.lean`), and compares the axioms Lean reports for every theorem in `CLAIM_MAP.tsv` with [AUDIT.md](AUDIT.md). Both `lean/comparator.json` (comparing standalone Mathlib-only `RegistryChallenge` against `RegistrySolution`) and `../comparator/comparator.json` (comparing `comparator/Challenge.lean` against `ResidualGrassmannian`) are checked in a sandbox with `lake comparator` using `nanoda 0.4.32` and `con-ron`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE).
