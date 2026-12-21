# Lean proofs: Fonarev's (2013) Fullness Conjecture Proved for Every Grassmannian

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_residual-category-conjecture-grassmannians).

This folder proves `48` signed Lean declarations for the paper in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`): `31` unconditional combinatorial, weight, and counting declarations (Section 2 canonical reduction graph finiteness and acyclicity on the invariant box, Lemma 3.0 weight argument, Section 4 in full, Lemma 5.1 covered families, and the Möbius length formula `R_{k,n}`), `1` unconditional categorical deduction (`prop_3_1_generates`, needing no named external input and no field linearity), and `16` conditional categorical deductions on an abstract triangulated category `C` taking explicit published inputs (fullness and phantom vanishing for all `1 ≤ k < n` from `StaircaseInput` and `KapranovGeneration` alone, Theorem 1.2(1) categorical reduction, Corollary 1.3 Short Diagrams Conjecture, and for the covered families `Covered k n` the Short Diagrams Conjecture, Residual Category generation, trivial Serre functor, and objectwise cyclic left-mutation polarization). Constructing `D^b(Gr(k, n))` and instantiating those `8` published inputs jointly in Lean lie outside this formalization. The comparison pair consists of a standalone Mathlib-only `RegistryChallenge.lean` and a `RegistrySolution.lean` importing the published `ResidualGrassmannian` proof library privately (`comparator.json`, `formalization.yaml`).

What is proved, what is taken as given, and what is excluded: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof (including `RegistrySolution`), checks the hashes of the frozen statement files, scans the sources (excluding only `RegistryChallenge.lean`'s intentional open proofs), and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 48 distinct declarations across 48 mapped rows (5 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE).
