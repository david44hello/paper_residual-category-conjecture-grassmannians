# Lean proofs: the residual category conjecture for Grassmannians

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_residual-category-conjecture-grassmannians).

This folder proves the theorems of the paper in Lean 4, with Lean's mathematical library. The combinatorial part is proved outright: the canonical reduction graph of Section 2.3 is finite and acyclic, the weight argument of Lemma 3.0, all results of Section 4, the covered families of Lemma 5.1, and the length formula. The theorems on the derived category are proved from published facts on the Schur bundles of `Gr(k, n)`, each an explicit hypothesis: the fullness of the minimal Lefschetz collection for all `1 ≤ k < n`, the categorical reduction of Theorem 1.2(1), and, for the covered families, the Short Diagrams Conjecture and the Residual Category Conjecture, with the trivial Serre functor and the cyclic action of the polarization. Every theorem uses only Lean's three standard axioms.

What is proved, and what is taken as given: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 48 distinct declarations across 48 mapped rows (5 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
