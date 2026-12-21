-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Proofs.Basic
public import ResidualGrassmannian.Proofs.Diagrams
public import ResidualGrassmannian.Proofs.MinLex
public import ResidualGrassmannian.Defs.Derived
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Combinatorics.Colex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Weights with nonzero cohomology

The inequalities for a weight `β` cut the two diagrams into blocks: the elements of `A` below
`n - t` are dominated, one by one, by the elements of `B` from `t` on, and the elements of `B`
below `t` by the elements of `A` from `n - t` on. To compare the blocks with the lexicographic
minimality of `A` and `B`, a finite set `X` of nonnegative integers is encoded by the number
`∑ x ∈ X, 2 ^ x`. This encoding is strictly monotone for the lexicographic order, and exchanging the
two blocks of a diagram changes it by an explicit linear formula. The four inequalities then form a
cycle, so all of them are equalities.
-/

@[expose] public section

namespace ResidualGrassmannian

open Finset

variable {k n : ℕ}

/-! ## The binary encoding of a finite set -/

/-- Sum `∑ x ∈ X, 2 ^ x.toNat` (on finite sets of nonnegative integers, the number whose binary
digits are the indicator of `X`). -/
def weightsVal (X : Finset ℤ) : ℕ := ∑ x ∈ X, 2 ^ x.toNat

/-- On finite sets of nonnegative integers, the binary encoding is strictly monotone for `LexLT`. -/
theorem weights_val_lt {X Y : Finset ℤ} (hX : ∀ x ∈ X, 0 ≤ x) (hY : ∀ y ∈ Y, 0 ≤ y)
    (h : LexLT X Y) : weightsVal X < weightsVal Y := by
  obtain ⟨r, hrY, hrX, hr⟩ := h
  have hr0 := hY r hrY
  have htop : X.filter (r < ·) = Y.filter (r < ·) := by
    ext s
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun hs => ⟨(hr s hs.2).1 hs.1, hs.2⟩, fun hs => ⟨(hr s hs.2).2 hs.1, hs.2⟩⟩
  have hlow : ∑ x ∈ X.filter (¬ r < ·), 2 ^ x.toNat < 2 ^ r.toNat := by
    have hinj : Set.InjOn Int.toNat (X.filter (¬ r < ·) : Set ℤ) := by
      intro x hx y hy hxy
      have h1 := hX x (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
      have h2 := hX y (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1
      omega
    rw [← Finset.sum_image (f := fun i : ℕ => 2 ^ i) hinj]
    refine Nat.geomSum_lt le_rfl fun i hi => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨hxX, hxr⟩ := Finset.mem_filter.1 hx
    have h1 := hX x hxX
    have h2 : x ≠ r := fun h => hrX (h ▸ hxX)
    omega
  have hhigh : 2 ^ r.toNat ≤ ∑ y ∈ Y.filter (¬ r < ·), 2 ^ y.toNat :=
    Finset.single_le_sum (f := fun y : ℤ => 2 ^ y.toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.2 ⟨hrY, lt_irrefl r⟩)
  unfold weightsVal
  rw [← Finset.sum_filter_add_sum_filter_not X (r < ·), htop,
    ← Finset.sum_filter_add_sum_filter_not Y (r < ·)]
  omega

/-- The binary encoding determines the set. -/
theorem weights_val_inj {X Y : Finset ℤ} (hX : ∀ x ∈ X, 0 ≤ x) (hY : ∀ y ∈ Y, 0 ≤ y)
    (h : weightsVal X = weightsVal Y) : X = Y := by
  rcases lexLT_trichotomy X Y with h1 | h1 | h1
  · exact absurd h (weights_val_lt hX hY h1).ne
  · exact h1
  · exact absurd h (weights_val_lt hY hX h1).ne'

/-! ## Increasing enumerations -/

/-- The parts of a set that is enumerated by a strictly increasing sequence. -/
theorem weights_parts_image {X : Finset ℤ} {d : ℕ → ℤ}
    (hmono : ∀ m m', m < m' → m' < k → d m < d m') (hX : X = (Finset.range k).image d) :
    X.card = k ∧ ∀ i : Fin k, parts k X i = d (k - 1 - i) - ((k - 1 - i : ℕ) : ℤ) := by
  have hinj : Set.InjOn d (Finset.range k : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_range.1 (Finset.mem_coe.1 hx)
    have hy' := Finset.mem_range.1 (Finset.mem_coe.1 hy)
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (hmono x y h hy').ne
    · exact h
    · exact absurd hxy (hmono y x h hx').ne'
  have hcard : X.card = k := by
    rw [hX, Finset.card_image_of_injOn hinj, Finset.card_range]
  refine ⟨hcard, fun i => ?_⟩
  have hf : (fun m : Fin k => d m) = X.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard
      (fun m => by rw [hX]; exact Finset.mem_image_of_mem d (Finset.mem_range.2 m.isLt))
      (fun m m' hmm => hmono m m' hmm m'.isLt)
  have hrev : ((i.rev : Fin k) : ℕ) = k - 1 - i := by
    rw [Fin.val_rev]
    omega
  rw [diagrams_parts_eq hcard, ← hf]
  simp only [hrev]

/-- The increasing enumeration of a diagram, as a sequence of integers, in terms of the parts. -/
theorem weights_exists_enum {X : Finset ℤ} (hX : X.card = k) :
    ∃ d : ℕ → ℤ, (∀ m m', m < m' → m' < k → d m < d m') ∧ X = (Finset.range k).image d ∧
      ∀ (m : ℕ) (i : Fin k), m + i + 1 = k → d m = parts k X i + m := by
  refine ⟨fun m => if h : m < k then X.orderEmbOfFin hX ⟨m, h⟩ else 0, ?_, ?_, ?_⟩
  · intro m m' h h'
    simp only [h', h.trans h', dite_true]
    exact (X.orderEmbOfFin hX).lt_iff_lt.2 h
  · ext x
    rw [diagrams_mem_iff hX, Finset.mem_image]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m, Finset.mem_range.2 m.isLt, by simp⟩
    · rintro ⟨m, hm, rfl⟩
      have hm' := Finset.mem_range.1 hm
      exact ⟨⟨m, hm'⟩, by simp [hm']⟩
  · intro m i h
    have hm : m < k := by omega
    have hrev : (⟨m, hm⟩ : Fin k).rev = i := Fin.ext (by rw [Fin.val_rev]; simp only; omega)
    simp only [hm, dite_true]
    rw [diagrams_parts_rev hX, hrev]

/-! ## Exchanging the two blocks of a diagram -/

/-- Let `A` be minimal upper triangular with increasing enumeration `a`, let `n = T + S`,
`k = J + L` and `k T = L n`, and let exactly the first `J` elements of `A` be less than `S`. The
diagram at `-T` consists of the last `L` elements, moved down by `S`, and the first `J` elements,
moved up by `T`. Its encoding is at least the encoding of `A`. -/
theorem weights_rotate (hk : 0 < k) (hkn : k < n) {A : Finset ℤ}
    (hA : IsMinUpperTriangular k n A) {a : ℕ → ℤ}
    (hmono : ∀ m m', m < m' → m' < k → a m < a m') (himg : A = (Finset.range k).image a)
    {J L T S : ℕ} (hJL : J + L = k) (hTS : T + S = n) (hT : k * T = L * n)
    (hlow : ∀ m < J, a m < S) (hhigh : ∀ m < L, (S : ℤ) ≤ a (J + m)) :
    weightsVal A = ∑ m ∈ Finset.range J, 2 ^ (a m).toNat +
        2 ^ S * ∑ m ∈ Finset.range L, 2 ^ (a (J + m) - S).toNat ∧
      weightsVal (diagramAt n (gen n A) (-(T : ℤ))) =
        ∑ m ∈ Finset.range L, 2 ^ (a (J + m) - S).toNat +
          2 ^ T * ∑ m ∈ Finset.range J, 2 ^ (a m).toNat ∧
      weightsVal A ≤ weightsVal (diagramAt n (gen n A) (-(T : ℤ))) := by
  have hn : 0 < n := by omega
  have hZ : IsPeriodicSet k n (gen n A) := (minlex_isConfig hA.diagram).gen_periodic hn
  have hmemA : ∀ m < k, a m ∈ A := fun m hm => by
    rw [himg]
    exact Finset.mem_image_of_mem a (Finset.mem_range.2 hm)
  have hbound : ∀ m < k, 0 ≤ a m ∧ a m < n := fun m hm =>
    Finset.mem_Ico.1 (hA.diagram.subset (hmemA m hm))
  have hsum : ∀ {d : ℕ → ℤ}, (∀ m m', m < m' → m' < k → d m < d m') →
      weightsVal ((Finset.range k).image d) = ∑ m ∈ Finset.range k, 2 ^ (d m).toNat := by
    intro d hd
    unfold weightsVal
    refine Finset.sum_image fun x hx y hy hxy => ?_
    have hx' := Finset.mem_range.1 (Finset.mem_coe.1 hx)
    have hy' := Finset.mem_range.1 (Finset.mem_coe.1 hy)
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (hd x y h hy').ne
    · exact h
    · exact absurd hxy (hd y x h hx').ne'
  -- the enumeration of the rotated diagram
  set d : ℕ → ℤ := fun m => if m < L then a (J + m) - S else a (m - L) + T with hd
  have hd1 : ∀ m < L, d m = a (J + m) - S := fun m hm => by simp only [hd, ite_eq_left hm]
  have hd2 : ∀ m, d (L + m) = a m + T := fun m => by
    simp only [hd, ite_eq_right (by omega : ¬ L + m < L), Nat.add_sub_cancel_left]
  have hdmono : ∀ m m', m < m' → m' < k → d m < d m' := by
    intro m m' h h'
    rcases lt_or_ge m' L with h1 | h1
    · rw [hd1 m (h.trans h1), hd1 m' h1]
      have := hmono (J + m) (J + m') (by omega) (by omega)
      omega
    · obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [hd2]
      rcases lt_or_ge m L with h2 | h2
      · rw [hd1 m h2]
        have h3 := (hbound (J + m) (by omega)).2
        have h4 := (hbound q' (by omega)).1
        omega
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h2
        rw [hd2]
        have := hmono q q' (by omega) (by omega)
        omega
  have hDdiag := hZ.diagramAt_diagram (-(T : ℤ))
  obtain ⟨hDcard, hDparts⟩ := weights_parts_image hdmono rfl
  have hD : diagramAt n (gen n A) (-(T : ℤ)) = (Finset.range k).image d := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hDdiag.card, hDcard])
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
    have hm' := Finset.mem_range.1 hm
    rw [mem_diagramAt]
    rcases lt_or_ge m L with h1 | h1
    · rw [hd1 m h1]
      have h2 := hbound (J + m) (by omega)
      have h3 := hhigh m h1
      refine ⟨by omega, mem_gen.2 ⟨a (J + m), hmemA _ (by omega), -1, ?_⟩⟩
      rw [← hTS]
      push_cast
      ring
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [hd2]
      have h2 := hbound q (by omega)
      have h3 := hlow q (by omega)
      refine ⟨by omega, ?_⟩
      rw [add_neg_cancel_right]
      exact subset_gen (hmemA q (by omega))
  -- the rotated diagram is upper triangular
  have hslope : ∀ m < k, (k : ℤ) * a m ≤ n * m := by
    intro m hm
    have h1 := hA.upper ⟨k - 1 - m, by omega⟩
    rw [(weights_parts_image hmono himg).2] at h1
    have h2 : k - 1 - (k - 1 - m) = m := by omega
    have h3 : ((k - 1 - m : ℕ) : ℤ) = k - 1 - m := by omega
    simp only [h2, h3] at h1
    linarith
  have hTz : (k : ℤ) * T = L * n := by exact_mod_cast hT
  have hTSz : (T : ℤ) + S = n := by exact_mod_cast hTS
  have hJLz : (J : ℤ) + L = k := by exact_mod_cast hJL
  have hdslope : ∀ m < k, (k : ℤ) * d m ≤ n * m := by
    intro m hm
    rcases lt_or_ge m L with h1 | h1
    · rw [hd1 m h1]
      have h2 := hslope (J + m) (by omega)
      have h3 : (k : ℤ) * S = J * n := by
        have : (S : ℤ) = n - T := by linarith
        rw [this, mul_sub, hTz, ← hJLz]
        ring
      push_cast at h2
      linarith
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [hd2]
      have h2 := hslope q (by omega)
      push_cast
      linarith
  have hDupper : IsUpperTriangular k n (diagramAt n (gen n A) (-(T : ℤ))) := by
    intro i
    rw [hD, hDparts]
    have h1 := hdslope (k - 1 - i) (by omega)
    have h2 : ((k - 1 - i : ℕ) : ℤ) = k - 1 - (i : ℕ) := by omega
    rw [h2] at h1 ⊢
    linarith
  have hnot : ¬ LexLT (diagramAt n (gen n A) (-(T : ℤ))) A := by
    have h1 := minlex_iterate_eq hk hkn (Z := gen n A) hA.diagram (a := 0)
      (fun r => by rw [add_zero]) T
    rw [zero_sub] at h1
    have h2 := hA.minimal T
    rw [h1] at h2
    exact h2 hDupper
  have hAnonneg : ∀ x ∈ A, 0 ≤ x := fun x hx => (Finset.mem_Ico.1 (hA.diagram.subset hx)).1
  have hDnonneg : ∀ x ∈ diagramAt n (gen n A) (-(T : ℤ)), 0 ≤ x := fun x hx =>
    (Finset.mem_Ico.1 (hDdiag.subset hx)).1
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [himg, hsum hmono, ← hJL, Finset.sum_range_add]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have h1 := hhigh m (Finset.mem_range.1 hm)
    rw [← pow_add]
    congr 1
    omega
  · rw [hD, hsum hdmono, ← hJL, add_comm J L, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [hd1 m (Finset.mem_range.1 hm)]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      have h1 := (hbound m (by omega)).1
      rw [hd2, ← pow_add]
      congr 1
      omega
  · rcases lexLT_trichotomy A (diagramAt n (gen n A) (-(T : ℤ))) with h | h | h
    · exact (weights_val_lt hAnonneg hDnonneg h).le
    · exact le_of_eq (congrArg weightsVal h)
    · exact absurd h hnot

/-- A cycle of four inequalities between the encodings of the blocks: all are equalities. -/
theorem weights_cycle {x y u v P Q : ℕ} (hP : 2 ≤ P) (hQ : 2 ≤ Q)
    (h1 : x + Q * y ≤ y + P * x) (h2 : u + P * v ≤ v + Q * u) (h3 : x ≤ v) (h4 : u ≤ y) :
    x = v ∧ u = y ∧ x + Q * y = y + P * x := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ P by omega)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ Q by omega)
  have h5 : p * x ≤ p * v := Nat.mul_le_mul_left p h3
  have h6 : q * u ≤ q * y := Nat.mul_le_mul_left q h4
  rw [add_mul, add_mul] at h1 h2
  have h7 : v ≤ x := Nat.le_of_mul_le_mul_left (show p * v ≤ p * x by omega) (by omega)
  have h8 : y ≤ u := Nat.le_of_mul_le_mul_left (show q * y ≤ q * u by omega) (by omega)
  refine ⟨by omega, by omega, ?_⟩
  rw [add_mul, add_mul]
  omega

/-! ## The inequalities for the weight -/

theorem weights_upper {A B : Finset ℤ} {t r : ℤ} {β : Fin k → ℤ}
    (hβ : IsBottWeight k n A B t β r) (x i c : Fin k) (h : (x : ℕ) + c + 1 = i + k) :
    β x ≤ parts k B i - parts k A c := by
  have hrev : ((c.rev : Fin k) : ℕ) = k - (c + 1) := Fin.val_rev c
  have h1 : (i : ℕ) + (c.rev : Fin k) < k := by omega
  have h2 := hβ.upper i c.rev h1
  rw [Fin.rev_rev] at h2
  have h3 : (⟨i + (c.rev : Fin k), h1⟩ : Fin k) = x := Fin.ext (by simp only; omega)
  rwa [h3] at h2

theorem weights_lower {A B : Finset ℤ} {t r : ℤ} {β : Fin k → ℤ}
    (hβ : IsBottWeight k n A B t β r) (x c j : Fin k) (h : (x : ℕ) + j = c) :
    parts k B c - parts k A j ≤ β x := by
  have hrev : ((c.rev : Fin k) : ℕ) = k - (c + 1) := Fin.val_rev c
  have h1 : ((c.rev : Fin k) : ℕ) + j < k := by omega
  have h2 := hβ.lower c.rev j h1
  rw [Fin.rev_rev] at h2
  have h3 : Fin.rev (⟨(c.rev : Fin k) + j, h1⟩ : Fin k) = x :=
    Fin.ext (by rw [Fin.val_rev]; simp only; omega)
  rwa [h3] at h2

/-- The entries of the sequence change sign at some index `J` with `0 < J < k`: they are at least
`n - k` before `J` and negative from `J` on. -/
theorem weights_cut (hk : 0 < k) {A B : Finset ℤ}
    (hA : IsMinUpperTriangular k n A) (hB : IsMinUpperTriangular k n B) (hkn : k < n) {t r : ℤ}
    (ht0 : 0 < t) (htn : t < n) {β : Fin k → ℤ} (hβ : IsBottWeight k n A B t β r) :
    ∃ J : ℕ, 0 < J ∧ J < k ∧ (∀ i : Fin k, (i : ℕ) < J → (n : ℤ) - k ≤ bottEntry n β t i) ∧
      ∀ i : Fin k, J ≤ (i : ℕ) → bottEntry n β t i < 0 := by
  classical
  have hlast : ∀ X : Finset ℤ, IsMinUpperTriangular k n X →
      parts k X ⟨k - 1, by omega⟩ = 0 := by
    intro X hX
    have h1 := hX.upper ⟨k - 1, by omega⟩
    have h2 := (((parts_bijOn_proof hkn).mapsTo hX.diagram).2 ⟨k - 1, by omega⟩).1
    have h3 : ((k - 1 : ℕ) : ℤ) = k - 1 := by omega
    simp only [h3] at h1
    have hk' : (0 : ℤ) < k := by exact_mod_cast hk
    have h4 : (k : ℤ) * parts k X ⟨k - 1, by omega⟩ ≤ k * 0 := by linarith
    exact le_antisymm (le_of_mul_le_mul_left h4 hk') h2
  have hA0 := hlast A hA
  have hB0 := hlast B hB
  have hfirst : 0 ≤ bottEntry n β t ⟨0, hk⟩ := by
    have h1 := weights_lower hβ ⟨0, hk⟩ ⟨k - 1, by omega⟩ ⟨k - 1, by omega⟩ (by simp)
    unfold bottEntry
    simp only [Nat.cast_zero]
    linarith
  have hend : bottEntry n β t ⟨k - 1, by omega⟩ < 0 := by
    have h1 := weights_upper hβ ⟨k - 1, by omega⟩ ⟨k - 1, by omega⟩ ⟨k - 1, by omega⟩
      (by simp only; omega)
    rcases hβ.nonsingular ⟨k - 1, by omega⟩ with h2 | h2
    · exact h2
    · exfalso
      unfold bottEntry at h2
      have h3 : ((k - 1 : ℕ) : ℤ) = k - 1 := by omega
      simp only [h3] at h2
      linarith
  have hex : ∃ J : ℕ, ∃ h : J < k, bottEntry n β t ⟨J, h⟩ < 0 := ⟨k - 1, by omega, hend⟩
  obtain ⟨J, ⟨hJk, hJneg⟩, hmin⟩ : ∃ J : ℕ, (∃ h : J < k, bottEntry n β t ⟨J, h⟩ < 0) ∧
      ∀ i < J, ¬ ∃ h : i < k, bottEntry n β t ⟨i, h⟩ < 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  refine ⟨J, ?_, hJk, fun i hi => ?_, fun i hi => ?_⟩
  · rw [Nat.pos_iff_ne_zero]
    intro h0
    have h1 : (⟨J, hJk⟩ : Fin k) = ⟨0, hk⟩ := Fin.ext h0
    rw [h1] at hJneg
    exact absurd hJneg (not_lt.2 hfirst)
  · rcases hβ.nonsingular i with h1 | h1
    · exact absurd ⟨i.isLt, h1⟩ (hmin i hi)
    · exact h1
  · have h1 := hβ.antitone (show (⟨J, hJk⟩ : Fin k) ≤ i from hi)
    unfold bottEntry at hJneg ⊢
    have h2 : (J : ℤ) ≤ (i : ℕ) := by exact_mod_cast hi
    simp only at hJneg
    linarith

/-- The degree of the cohomology, from the index at which the entries change sign. -/
theorem weights_degree (hkn : k < n) {A B : Finset ℤ} {t r : ℤ} {β : Fin k → ℤ}
    (hβ : IsBottWeight k n A B t β r) {J L : ℕ} (hJL : J + L = k)
    (hpos : ∀ i : Fin k, (i : ℕ) < J → (n : ℤ) - k ≤ bottEntry n β t i)
    (hneg : ∀ i : Fin k, J ≤ (i : ℕ) → bottEntry n β t i < 0) :
    r = L * ((n : ℤ) - k) := by
  have hterm : ∀ i : Fin k,
      (((Finset.Ico 0 ((n : ℤ) - k)).filter (bottEntry n β t i < ·)).card : ℤ) =
        (fun m : ℕ => if m < J then (0 : ℤ) else (n : ℤ) - k) i := by
    intro i
    simp only
    split_ifs with h
    · have h1 := hpos i h
      rw [Finset.filter_eq_empty_iff.2, Finset.card_empty, Nat.cast_zero]
      intro x hx
      have := (Finset.mem_Ico.1 hx).2
      omega
    · have h1 := hneg i (by omega)
      rw [Finset.filter_true_of_mem, Int.card_Ico]
      · omega
      · intro x hx
        have := (Finset.mem_Ico.1 hx).1
        omega
  rw [hβ.degree, Finset.sum_congr rfl fun i _ => hterm i,
    Fin.sum_univ_eq_sum_range (fun m : ℕ => if m < J then (0 : ℤ) else (n : ℤ) - k) k, ← hJL,
    Finset.sum_range_add,
    Finset.sum_eq_zero fun m hm => ite_eq_left (Finset.mem_range.1 hm),
    Finset.sum_congr rfl fun m _ => ite_eq_right (by omega : ¬ J + m < J),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, zero_add]

/-- Lemma 3.0, combinatorial part: if a weight `β` satisfies the necessary Weyl inequalities (3.0)
and Borel-Weil-Bott nonsingularity/inversion conditions (`IsBottWeight`) for two minimal upper
triangular diagrams `λ`, `μ` at `0 < t < n`, then `λ = μ`, `o(λ) ∣ t` and `n * r = k * t * (n - k)`. -/
theorem lemma_3_0_proof (hk : 0 < k) (hkn : k < n) {A B : Finset ℤ}
    (hA : IsMinUpperTriangular k n A) (hB : IsMinUpperTriangular k n B) {t r : ℤ}
    (ht0 : 0 < t) (htn : t < n) {β : Fin k → ℤ} (hβ : IsBottWeight k n A B t β r) :
    A = B ∧ (period (gen n A) : ℤ) ∣ t ∧ (n : ℤ) * r = k * t * ((n : ℤ) - k) := by
  have hn : 0 < n := by omega
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  obtain ⟨J, hJ0, hJk, hpos, hneg⟩ := weights_cut hk hA hB hkn ht0 htn hβ
  obtain ⟨L, hJL⟩ := Nat.exists_eq_add_of_le hJk.le
  have hJLz : (J : ℤ) + L = k := by exact_mod_cast hJL.symm
  obtain ⟨T, rfl⟩ := Int.eq_ofNat_of_zero_le ht0.le
  obtain ⟨S, hTS⟩ := Nat.exists_eq_add_of_le (show T ≤ n by omega)
  have hTSz : (T : ℤ) + S = n := by exact_mod_cast hTS.symm
  have hAparts := ((parts_bijOn_proof hkn).mapsTo hA.diagram).2
  have hBparts := ((parts_bijOn_proof hkn).mapsTo hB.diagram).2
  -- the two entries of `β` around the cut
  have hβ1 : (T : ℤ) - L ≤ β ⟨J - 1, by omega⟩ := by
    have h1 := hpos ⟨J - 1, by omega⟩ (by simp only; omega)
    unfold bottEntry at h1
    simp only at h1
    omega
  have hβ2 : β ⟨J, hJk⟩ ≤ (T : ℤ) - L - (n - k) := by
    have h1 := hneg ⟨J, hJk⟩ le_rfl
    unfold bottEntry at h1
    simp only at h1
    omega
  -- `k t = l n`
  have hkT : (k : ℤ) * T = L * n := by
    have h1 := weights_upper hβ ⟨J - 1, by omega⟩ ⟨J - 1, by omega⟩ ⟨k - 1, by omega⟩
      (by simp only; omega)
    have h2 := (hAparts ⟨k - 1, by omega⟩).1
    have h3 := hB.upper ⟨J - 1, by omega⟩
    have h4 := weights_lower hβ ⟨J, hJk⟩ ⟨k - 1, by omega⟩ ⟨L - 1, by omega⟩ (by simp only; omega)
    have h5 := (hBparts ⟨k - 1, by omega⟩).1
    have h6 := hA.upper ⟨L - 1, by omega⟩
    have h7 : ((J - 1 : ℕ) : ℤ) = J - 1 := by omega
    have h8 : ((L - 1 : ℕ) : ℤ) = L - 1 := by omega
    simp only [h7] at h3
    simp only [h8] at h6
    have h9 := mul_le_mul_of_nonneg_left
      (show (T : ℤ) - L ≤ parts k B ⟨J - 1, by omega⟩ by linarith) hk'.le
    have h10 := mul_le_mul_of_nonneg_left
      (show (n : ℤ) - k - (T - L) ≤ parts k A ⟨L - 1, by omega⟩ by linarith) hk'.le
    have h11 : (J : ℤ) = k - L := by linarith
    rw [h11] at h3
    have h12 : ((n : ℤ) - k) * (k - (k - L - 1 + 1)) = L * n - k * L := by ring
    have h13 : ((n : ℤ) - k) * (k - (L - 1 + 1)) = k * (n - k) - L * n + k * L := by ring
    rw [h12] at h3
    rw [h13] at h6
    have h14 : (k : ℤ) * (T - L) = k * T - k * L := by ring
    have h15 : (k : ℤ) * (n - k - (T - L)) = k * (n - k) - k * T + k * L := by ring
    rw [h14] at h9
    rw [h15] at h10
    linarith
  -- the domination of the blocks
  obtain ⟨a, hamono, haimg, haparts⟩ := weights_exists_enum hA.diagram.card
  obtain ⟨b, hbmono, hbimg, hbparts⟩ := weights_exists_enum hB.diagram.card
  have habound : ∀ m < k, 0 ≤ a m ∧ a m < n := fun m hm =>
    Finset.mem_Ico.1 (hA.diagram.subset
      (by rw [haimg]; exact Finset.mem_image_of_mem a (Finset.mem_range.2 hm)))
  have hbbound : ∀ m < k, 0 ≤ b m ∧ b m < n := fun m hm =>
    Finset.mem_Ico.1 (hB.diagram.subset
      (by rw [hbimg]; exact Finset.mem_image_of_mem b (Finset.mem_range.2 hm)))
  have hdom1 : ∀ m < J, a m ≤ b (L + m) - T := by
    intro m hm
    have h1 := weights_upper hβ ⟨J - 1, by omega⟩ ⟨J - 1 - m, by omega⟩ ⟨k - 1 - m, by omega⟩
      (by simp only; omega)
    rw [haparts m ⟨k - 1 - m, by omega⟩ (by simp only; omega),
      hbparts (L + m) ⟨J - 1 - m, by omega⟩ (by simp only; omega)]
    push_cast
    linarith
  have hdom2 : ∀ m < L, b m ≤ a (J + m) - S := by
    intro m hm
    have h1 := weights_lower hβ ⟨J, hJk⟩ ⟨k - 1 - m, by omega⟩ ⟨L - 1 - m, by omega⟩
      (by simp only; omega)
    rw [hbparts m ⟨k - 1 - m, by omega⟩ (by simp only; omega),
      haparts (J + m) ⟨L - 1 - m, by omega⟩ (by simp only; omega)]
    push_cast
    linarith
  -- the encodings of the two diagrams and of their rotations
  have hkTnat : k * T = L * n := by exact_mod_cast hkT
  have hkSnat : k * S = J * n := by
    have h1 : (k : ℤ) * S = J * n := by
      have h2 : (S : ℤ) = n - T := by linarith
      rw [h2, mul_sub, hkT, ← hJLz]
      ring
    exact_mod_cast h1
  obtain ⟨hA1, hA2, hA3⟩ := weights_rotate hk hkn hA hamono haimg hJL.symm hTS.symm hkTnat
    (fun m hm => by
      have h1 := hdom1 m hm
      have h2 := (hbbound (L + m) (by omega)).2
      omega)
    (fun m hm => by
      have h1 := hdom2 m hm
      have h2 := (hbbound m (by omega)).1
      omega)
  obtain ⟨hB1, hB2, hB3⟩ := weights_rotate hk hkn hB hbmono hbimg (J := L) (L := J) (T := S)
    (S := T) (by omega) (by omega) hkSnat
    (fun m hm => by
      have h1 := hdom2 m hm
      have h2 := (habound (J + m) (by omega)).2
      omega)
    (fun m hm => by
      have h1 := hdom1 m hm
      have h2 := (habound m (by omega)).1
      omega)
  have hle1 : ∑ m ∈ Finset.range J, 2 ^ (a m).toNat ≤
      ∑ m ∈ Finset.range J, 2 ^ (b (L + m) - T).toNat :=
    Finset.sum_le_sum fun m hm => Nat.pow_le_pow_right (by omega)
      (Int.toNat_le_toNat (hdom1 m (Finset.mem_range.1 hm)))
  have hle2 : ∑ m ∈ Finset.range L, 2 ^ (b m).toNat ≤
      ∑ m ∈ Finset.range L, 2 ^ (a (J + m) - S).toNat :=
    Finset.sum_le_sum fun m hm => Nat.pow_le_pow_right (by omega)
      (Int.toNat_le_toNat (hdom2 m (Finset.mem_range.1 hm)))
  have hS0 : S ≠ 0 := by omega
  have hT0 : T ≠ 0 := by omega
  have hcA := hA3
  rw [hA1, hA2] at hcA
  have hcB := hB3
  rw [hB1, hB2] at hcB
  obtain ⟨he1, he2, he3⟩ := weights_cycle (Nat.le_self_pow hT0 2) (Nat.le_self_pow hS0 2)
    hcA hcB hle1 hle2
  have hAnonneg : ∀ x ∈ A, 0 ≤ x := fun x hx => (Finset.mem_Ico.1 (hA.diagram.subset hx)).1
  have hBnonneg : ∀ x ∈ B, 0 ≤ x := fun x hx => (Finset.mem_Ico.1 (hB.diagram.subset hx)).1
  have hZ : IsPeriodicSet k n (gen n A) := (minlex_isConfig hA.diagram).gen_periodic hn
  refine ⟨weights_val_inj hAnonneg hBnonneg ?_, ?_, ?_⟩
  · rw [hA1, hB1, he2, ← he1]
    exact he3
  · have h1 : A = diagramAt n (gen n A) (-(T : ℤ)) := by
      refine weights_val_inj hAnonneg
        (fun x hx => (mem_diagramAt.1 hx).1.1) ?_
      rw [hA1, hA2]
      exact he3
    have h2 : A = diagramAt n (gen n A) 0 := by
      ext x
      rw [mem_diagramAt, add_zero]
      exact minlex_mem_iff_gen hA.diagram.subset
    have h3 := minlex_period_dvd_of_diagramAt_eq hn hZ (h2.symm.trans h1)
    rwa [zero_sub, neg_neg] at h3
  · rw [weights_degree hkn hβ hJL.symm hpos hneg, hkT]
    ring

end ResidualGrassmannian
