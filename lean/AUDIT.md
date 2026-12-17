# Kernel axiom audit

Lean reported dependencies for 48 distinct declarations in 48 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 5.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ResidualGrassmannian.cor_1_3` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.cyclicShift_translate` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.diagram_inBox` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.lemma_2_2_1_card` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.lemma_2_2_1_generators` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.lemma_2_2_1_minLex` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.lemma_2_2_1_upper` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.lemma_2_2_2_left` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.lemma_2_2_2_right` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.lemma_2_2_3_left` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.lemma_2_2_3_right` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.lemma_3_0` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.lemma_3_0_ext` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.lemma_4_1` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.lemma_4_1_invariant` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.lemma_5_1` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.lex_iff_parts_lex` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.parts_bijOn` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.polarization_step` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.polarization_wrap` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.prop_3_1_exceptional` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.prop_3_1_generates` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.prop_3_1_orthogonal` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.prop_3_1_residual` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.prop_3_2_first` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.prop_3_2_second` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.prop_4_2` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.prop_4_3` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.prop_4_3_invariant` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.prop_4_4` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.residual_length` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.residual_object_exists` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.startVertex_head` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.thm_1_1_base_trichotomy` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.thm_1_1_fullness` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.thm_1_1_phantom` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.thm_1_1_residual` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.thm_1_1_serre` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.thm_1_1_short_diagrams` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.thm_1_2_1` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.thm_2_3_1` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.thm_2_3_2_head` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.thm_2_3_2_tail` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.thm_2_3_3_edge` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.thm_2_3_3_path` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.thm_2_3_4_dag` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.window_gen` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ResidualGrassmannian.window_property` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
