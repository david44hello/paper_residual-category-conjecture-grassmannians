# Fonarev's (2013) Fullness Conjecture Proved for Every Grassmannian

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25459081](https://doi.org/10.5281/zenodo.25459081) · [Zenodo (latest version): 10.5281/zenodo.25337137](https://doi.org/10.5281/zenodo.25337137) · [Published `v2` source commit `d4de2416`](https://github.com/david44hello/paper_residual-category-conjecture-grassmannians/tree/d4de2416642d9e096927b91c0790c03ce930e6da)

What is in this repository:

- [lean/](lean/README.md): Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization with a standalone Mathlib-only `RegistryChallenge.lean`, a `RegistrySolution.lean` importing the published `ResidualGrassmannian` proof library privately, `lean/comparator.json`, and `lean/formalization.yaml`, covering all `48` signed Lean declarations (`32` unconditional — `31` combinatorial, weight, and counting declarations plus `1` unconditional categorical deduction `prop_3_1_generates` — and `16` conditional categorical declarations taking subsets of `8` explicit published inputs; `0` custom axioms, `0` `sorry` in the proof library and `RegistrySolution.lean`).
- [comparator/](comparator/README.md): Companion `lake comparator` challenge (`comparator/Challenge.lean`) and configuration (`comparator/comparator.json`) targeting the library namespace `ResidualGrassmannian`.

## Scope and Exclusions

- **Unconditional combinatorial, weight, and counting results (`31` declarations):** Canonical staircase reduction graph finiteness and acyclicity on the invariant box (Theorem `2.3(1)–(4)`), Lemma `2.2`, Lemma `3.0` weight argument, Section `4` suffix-preservation / extremal-block rigidity / unconditional `a* = 0` lexicographic dominance, Lemma `5.1`, covered-family base trichotomy, and the Möbius length formula `R_{k,n}` on `residualIndex k n`.
- **Categorical deductions (`17` declarations in `section Derived`: `1` unconditional `prop_3_1_generates` + `16` conditional):** Stated for an abstract preadditive triangulated category `C` (among the `16` conditional declarations, `7` additionally assume `[Field 𝕜] [Linear 𝕜 C]` — with `thm_1_1_serre` also assuming `[∀ m : ℤ, (shiftFunctor C m).Linear 𝕜]` — and `9` need no field linearity; across all `17` categorical declarations, `7` require field linearity and `10` do not) with an object family `E : Finset ℤ → C` indexed by all finite subsets of `ℤ`. On configurations `X` with `k` elements and span less than `n` (`IsConfig k n X`), the intended external geometric interpretation in `D^b(Gr(k, n))` over an algebraically closed field of characteristic `0` is `E X = Σ^{α(X - min X)} U^*(min X)` (zero outside that domain). Constructing `D^b(Gr(k, n))` and jointly instantiating the `8` published inputs lie outside Lean.
- **Covered families (`Covered k n`):** Theorem `1.1(2)` (Short Diagrams Conjecture, Residual Category generation, trivial Serre functor `HasTrivialSerreFunctor`, and objectwise cyclic left-mutation polarization) applies when `gcd(k, n)` is prime or `1`, `min(k, n - k) ∈ {1, 2, 3, 4, 5, 6, 7, 9}`, or `n ≤ 19`.
- **Five exclusions from the paper:** (1) exact staircase sequences as complexes of vector bundles (Proposition `2.1`), (2) admissibility of the subcategory in Proposition `3.1(2)`, (3) `K_0` and the derived equivalence `ℛ_{k,n} ≃ D^b(k^{R_{k,n}})`, (4) the objectwise Serre clause of Corollary `1.3` outside the covered families, and (5) Remark `1.4` and Section `6` worked examples and computer search.

See [lean/README.md](lean/README.md) and [lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv) for the full theorem-by-theorem map and verification details.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE).
