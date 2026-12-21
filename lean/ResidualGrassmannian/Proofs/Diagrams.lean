-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Proofs.Basic
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Diagrams, their parts, and the cyclic action

The parts of a `k`-element set `A = {a_1 < ... < a_k}` are read off its increasing enumeration.
This file compares the order of shifted subsets with the lexicographic order of partitions, shows
that shifted subsets and partitions in the rectangle correspond bijectively, describes the cyclic
action as a translation, and characterizes upper triangular diagrams by global minima of the
height.
-/

@[expose] public section

namespace ResidualGrassmannian

open Finset

variable {k n : ℕ}

/-! ## Helper lemmas on enumerations -/

theorem diagrams_parts_eq {A : Finset ℤ} (hA : A.card = k) (i : Fin k) :
    parts k A i = A.orderEmbOfFin hA i.rev - (i.rev : ℕ) := by
  rw [parts, dite_eq_left hA]

theorem diagrams_parts_rev {A : Finset ℤ} (hA : A.card = k) (m : Fin k) :
    A.orderEmbOfFin hA m = parts k A m.rev + (m : ℕ) := by
  rw [diagrams_parts_eq hA, Fin.rev_rev]
  ring

theorem diagrams_mem_iff {A : Finset ℤ} (hA : A.card = k) {x : ℤ} :
    x ∈ A ↔ ∃ m : Fin k, A.orderEmbOfFin hA m = x := by
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin A hA, Set.mem_range]

/-- A strictly increasing integer sequence grows at least as fast as its index. -/
theorem diagrams_strictMono_add {f : Fin k → ℤ} (hf : StrictMono f) :
    ∀ (d : ℕ) (a b : Fin k), (b : ℕ) = a + d → f a + d ≤ f b := by
  intro d
  induction d with
  | zero =>
    intro a b h
    have : a = b := Fin.ext (by lia)
    simp [this]
  | succ d ih =>
    intro a b h
    have hb := b.isLt
    have h1 := ih a ⟨a + d, by lia⟩ rfl
    have h2 : f ⟨a + d, by lia⟩ < f b := hf (Fin.lt_def.mpr (by simp; lia))
    push_cast
    linarith

theorem diagrams_strictMono_sub_le {f : Fin k → ℤ} (hf : StrictMono f) {a b : Fin k}
    (hab : a ≤ b) : f a - (a : ℕ) ≤ f b - (b : ℕ) := by
  have hab' : (a : ℕ) ≤ b := hab
  have h := diagrams_strictMono_add hf (b - a) a b (by lia)
  rw [Nat.cast_sub hab'] at h
  linarith

/-- A `k`-element set is determined by its parts. -/
theorem diagrams_parts_injective {A B : Finset ℤ} (hA : A.card = k) (hB : B.card = k)
    (h : parts k A = parts k B) : A = B := by
  ext x
  rw [diagrams_mem_iff hA, diagrams_mem_iff hB]
  simp only [diagrams_parts_rev, h]

/-- The lexicographic order of partitions implies the order of shifted subsets. -/
theorem diagrams_lexLT_of_parts {A B : Finset ℤ} (hA : A.card = k) (hB : B.card = k)
    (h : toLex (parts k A) < toLex (parts k B)) : LexLT A B := by
  obtain ⟨i, hi, hlt⟩ := h
  have heq : ∀ m : Fin k, i.rev < m → A.orderEmbOfFin hA m = B.orderEmbOfFin hB m := by
    intro m hm
    rw [diagrams_parts_rev, diagrams_parts_rev]
    have := hi m.rev (Fin.rev_lt_iff.mpr hm)
    simpa using this
  have hlt' : A.orderEmbOfFin hA i.rev < B.orderEmbOfFin hB i.rev := by
    rw [diagrams_parts_rev, diagrams_parts_rev, Fin.rev_rev]
    have : parts k A i < parts k B i := hlt
    linarith
  refine ⟨B.orderEmbOfFin hB i.rev, Finset.orderEmbOfFin_mem B hB _, ?_, ?_⟩
  · rw [diagrams_mem_iff hA]
    rintro ⟨m, hm⟩
    have h1 : i.rev < m := (A.orderEmbOfFin hA).lt_iff_lt.mp (by rw [hm]; exact hlt')
    rw [heq m h1] at hm
    exact h1.ne' ((B.orderEmbOfFin hB).injective hm)
  · intro s hs
    rw [diagrams_mem_iff hA, diagrams_mem_iff hB]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m, (heq m ((A.orderEmbOfFin hA).lt_iff_lt.mp (hlt'.trans hs))).symm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m, heq m ((B.orderEmbOfFin hB).lt_iff_lt.mp hs)⟩

/-! ## The lexicographic order and the parts -/

/-- Section 2.2: the order `LexLT` on shifted subsets is the lexicographic order of partitions. -/
theorem lex_iff_parts_lex_proof {A B : Finset ℤ} (hA : IsDiagram k n A) (hB : IsDiagram k n B) :
    LexLT A B ↔ toLex (parts k A) < toLex (parts k B) := by
  refine ⟨fun h => ?_, diagrams_lexLT_of_parts hA.card hB.card⟩
  rcases lt_trichotomy (toLex (parts k A)) (toLex (parts k B)) with h1 | h1 | h1
  · exact h1
  · have hAB : A = B := diagrams_parts_injective hA.card hB.card (toLex.injective h1)
    exact absurd (hAB ▸ h) (LexLT.irrefl A)
  · exact absurd (diagrams_lexLT_of_parts hB.card hA.card h1) h.asymm

/-- Section 1: the parts of a shifted subset of `[0, n - 1]` form a partition in the
`k × (n - k)` rectangle, and every such partition arises from exactly one shifted subset. -/
theorem parts_bijOn_proof (hkn : k < n) :
    Set.BijOn (parts k) {A | IsDiagram k n A}
      {l : Fin k → ℤ | Antitone l ∧ ∀ i, 0 ≤ l i ∧ l i ≤ (n : ℤ) - k} := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    have hA : IsDiagram k n A := hA
    have hmono := (A.orderEmbOfFin hA.card).strictMono
    have hmem : ∀ m, 0 ≤ A.orderEmbOfFin hA.card m ∧ A.orderEmbOfFin hA.card m < n := fun m =>
      Finset.mem_Ico.mp (hA.subset (Finset.orderEmbOfFin_mem A hA.card m))
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [diagrams_parts_eq hA.card, diagrams_parts_eq hA.card]
      exact diagrams_strictMono_sub_le hmono (Fin.rev_le_rev.mpr hij)
    · have hk : 0 < k := i.pos
      rw [diagrams_parts_eq hA.card]
      have h0 := diagrams_strictMono_sub_le hmono
        (show (⟨0, hk⟩ : Fin k) ≤ i.rev from Fin.le_def.mpr (Nat.zero_le _))
      have h1 := diagrams_strictMono_sub_le hmono
        (show i.rev ≤ (⟨k - 1, by lia⟩ : Fin k) from Fin.le_def.mpr (by simp; lia))
      have h2 := (hmem ⟨0, hk⟩).1
      have h3 := (hmem ⟨k - 1, by lia⟩).2
      have h4 : ((k - 1 : ℕ) : ℤ) = k - 1 := by lia
      simp only [h4, Nat.cast_zero] at h0 h1
      constructor <;> linarith
  · intro A hA B hB h
    exact diagrams_parts_injective (IsDiagram.card hA) (IsDiagram.card hB) h
  · rintro l ⟨hl, hb⟩
    set f : Fin k → ℤ := fun m => l m.rev + (m : ℕ) with hf
    have hmono : StrictMono f := by
      intro a b hab
      have h1 : l a.rev ≤ l b.rev := hl (Fin.rev_le_rev.mpr hab.le)
      have h2 : (a : ℕ) < b := hab
      simp only [hf]
      lia
    have hcard : (Finset.univ.image f).card = k := by
      rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
    refine ⟨Finset.univ.image f, ⟨hcard, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hx
      have h1 := hb m.rev
      have h2 := m.isLt
      simp only [hf, Finset.mem_Ico]
      lia
    · funext i
      have h1 : f = (Finset.univ.image f).orderEmbOfFin hcard :=
        Finset.orderEmbOfFin_unique hcard (fun x => Finset.mem_image_of_mem f (Finset.mem_univ x))
          hmono
      rw [diagrams_parts_eq hcard, ← h1]
      simp [hf]

/-! ## The cyclic action -/

/-- Section 2.2: the cyclic action on diagrams is the translation `Z ↦ Z + 1` of periodic sets. -/
theorem cyclicShift_translate_proof (hk : 0 < k) (hkn : k < n) {A : Finset ℤ} (hA : IsDiagram k n A) :
    IsDiagram k n (cyclicShift n A) ∧ ∀ r : ℤ, r + 1 ∈ gen n (cyclicShift n A) ↔ r ∈ gen n A := by
  have hmem : ∀ x ∈ A, 0 ≤ x ∧ x < n := fun x hx => Finset.mem_Ico.mp (hA.subset hx)
  have hinj : Function.Injective (· + 1 : ℤ → ℤ) := add_left_injective 1
  unfold cyclicShift
  split_ifs with h
  · refine ⟨⟨?_, ?_⟩, fun r => ?_⟩
    · have h0 : (0 : ℤ) ∉ translate (A.erase ((n : ℤ) - 1)) 1 := by
        rw [mem_translate]
        intro h0
        have := (hmem _ (Finset.mem_of_mem_erase h0)).1
        linarith
      rw [Finset.card_insert_of_notMem h0, translate, Finset.card_image_of_injective _ hinj,
        Finset.card_erase_of_mem h, hA.card]
      lia
    · intro x hx
      rw [Finset.mem_insert, mem_translate, Finset.mem_erase] at hx
      rw [Finset.mem_Ico]
      rcases hx with rfl | ⟨h1, h2⟩
      · lia
      · have := hmem _ h2
        lia
    · rw [mem_gen, mem_gen]
      constructor
      · rintro ⟨x, hx, hd⟩
        rw [Finset.mem_insert, mem_translate, Finset.mem_erase] at hx
        rcases hx with rfl | ⟨-, h2⟩
        · refine ⟨_, h, ?_⟩
          rw [show r - ((n : ℤ) - 1) = (r + 1 - 0) - n by ring]
          exact dvd_sub_self_right.mpr hd
        · exact ⟨_, h2, by rwa [show r - (x - 1) = r + 1 - x by ring]⟩
      · rintro ⟨x, hx, hd⟩
        by_cases hxn : x = (n : ℤ) - 1
        · refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
          rw [show r + 1 - 0 = (r - x) + n by rw [hxn]; ring]
          exact dvd_add_self_right.mpr hd
        · refine ⟨x + 1, Finset.mem_insert_of_mem ?_, by rwa [show r + 1 - (x + 1) = r - x by ring]⟩
          rw [mem_translate, Finset.mem_erase, show x + 1 - 1 = x by ring]
          exact ⟨hxn, hx⟩
  · refine ⟨⟨?_, ?_⟩, fun r => ?_⟩
    · rw [translate, Finset.card_image_of_injective _ hinj, hA.card]
    · intro x hx
      rw [mem_translate] at hx
      rw [Finset.mem_Ico]
      have h1 := hmem _ hx
      have h2 : x - 1 ≠ n - 1 := fun e => h (e ▸ hx)
      lia
    · rw [mem_gen, mem_gen]
      constructor
      · rintro ⟨x, hx, hd⟩
        exact ⟨_, mem_translate.mp hx, by rwa [show r - (x - 1) = r + 1 - x by ring]⟩
      · rintro ⟨x, hx, hd⟩
        refine ⟨x + 1, mem_translate.mpr ?_, by rwa [show r + 1 - (x + 1) = r - x by ring]⟩
        rwa [show x + 1 - 1 = x by ring]

/-! ## Upper triangular diagrams and global minima -/

theorem diagrams_height_add_mul (hn : 0 < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z) (r j : ℤ) :
    height k n Z (r + j * n) = height k n Z r :=
  (show Function.Periodic (height k n Z) (n : ℤ) from hZ.height_add hn).int_mul j r

/-- The number of elements of `Z` in `[a, a + d_m)`, where `d_0 < d_1 < ...` enumerates the diagram
at `a`, is `m`. -/
theorem diagrams_count_eq {Z : Set ℤ} {a : ℤ} (hD : (diagramAt n Z a).card = k) (m : Fin k) :
    count Z a (a + (diagramAt n Z a).orderEmbOfFin hD m) = (m : ℕ) := by
  classical
  set d := (diagramAt n Z a).orderEmbOfFin hD with hd
  have hdm : ∀ j, (0 ≤ d j ∧ d j < n) ∧ d j + a ∈ Z := fun j =>
    mem_diagramAt.mp (Finset.orderEmbOfFin_mem _ hD j)
  have hinj : Function.Injective fun j : Fin k => d j + a := fun i j hij =>
    d.injective (add_right_cancel hij)
  have hset : ((Finset.Iio m).image fun j : Fin k => d j + a).card = (m : ℕ) := by
    rw [Finset.card_image_of_injective _ hinj, Fin.card_Iio]
  unfold count
  rw [← hset]
  congr 2
  ext x
  rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hx : x - a ∈ diagramAt n Z a := by
      rw [mem_diagramAt, show x - a + a = x by ring]
      have := (hdm m).1.2
      exact ⟨⟨by linarith, by linarith⟩, h3⟩
    obtain ⟨j, hj⟩ := (diagrams_mem_iff hD).mp hx
    have hj : d j = x - a := hj
    refine ⟨j, Finset.mem_Iio.mpr (d.lt_iff_lt.mp (by linarith)), by linarith⟩
  · rintro ⟨j, hj, rfl⟩
    have h1 := d.lt_iff_lt.mpr (Finset.mem_Iio.mp hj)
    have h2 := hdm j
    exact ⟨⟨by linarith, by linarith⟩, h2.2⟩

/-- The diagram at `a` is upper triangular exactly when the height at `a` is at most the height at
every element of the window at `a`. -/
theorem diagrams_upper_iff {Z : Set ℤ} (hZ : IsPeriodicSet k n Z) (a : ℤ) :
    IsUpperTriangular k n (diagramAt n Z a) ↔
      ∀ z ∈ Z, a ≤ z → z < a + n → height k n Z a ≤ height k n Z z := by
  have hD : (diagramAt n Z a).card = k := (hZ.diagramAt_diagram a).card
  have hdm : ∀ j, (0 ≤ (diagramAt n Z a).orderEmbOfFin hD j ∧
      (diagramAt n Z a).orderEmbOfFin hD j < n) ∧ (diagramAt n Z a).orderEmbOfFin hD j + a ∈ Z :=
    fun j => mem_diagramAt.mp (Finset.orderEmbOfFin_mem _ hD j)
  have hh : ∀ j, height k n Z (a + (diagramAt n Z a).orderEmbOfFin hD j) - height k n Z a =
      n * (j : ℕ) - k * (diagramAt n Z a).orderEmbOfFin hD j := fun j => by
    rw [height_sub k n Z (by linarith [(hdm j).1.1]), diagrams_count_eq hD j]
    ring
  constructor
  · intro h z hz h1 h2
    obtain ⟨m, hm⟩ := (diagrams_mem_iff hD (x := z - a)).mp
      (mem_diagramAt.mpr ⟨⟨by linarith, by linarith⟩, by rwa [show z - a + a = z by ring]⟩)
    have h3 := h m.rev
    rw [diagrams_parts_eq hD, Fin.rev_rev] at h3
    have h4 := hh m
    have h5 : ((m.rev : ℕ) : ℤ) = k - (m + 1) := by
      have := m.isLt
      rw [Fin.val_rev]
      lia
    rw [h5] at h3
    rw [hm] at h3 h4
    rw [show a + (z - a) = z by ring] at h4
    linarith
  · intro h i
    have h3 := h _ (hdm i.rev).2 (by linarith [(hdm i.rev).1.1]) (by linarith [(hdm i.rev).1.2])
    have h4 := hh i.rev
    rw [add_comm a] at h4
    rw [diagrams_parts_eq hD]
    have h5 : ((i.rev : ℕ) : ℤ) = k - (i + 1) := by
      have := i.isLt
      rw [Fin.val_rev]
      lia
    rw [h5] at h4 ⊢
    linarith

/-- Lemma 2.2(1), first part: for `a ∈ Z`, the diagram `λ(Z, a)` is upper triangular if and only
if `a mod n` is a global minimum of the height. -/
theorem lemma_2_2_1_upper_proof (hk : 0 < k) (hkn : k < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z)
    {a : ℤ} (ha : a ∈ Z) :
    IsUpperTriangular k n (diagramAt n Z a) ↔ a % n ∈ minSet k n Z := by
  have hn : 0 < n := by lia
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  rw [diagrams_upper_iff hZ]
  constructor
  · intro h
    refine emod_mem_minSet hn hZ fun s => ?_
    obtain ⟨c, hc⟩ := minSet_nonempty hn hZ
    -- the representative of `c` in the window at `a`
    have e : a + (c - a) % n = c + (-((c - a) / n)) * n := by
      have := Int.emod_add_mul_ediv (c - a) n
      linarith
    have h1 : a + (c - a) % n ∈ Z := by
      rw [e, hZ.mem_add_mul]
      exact mem_of_mem_minSet hk hc
    have h2 := h _ h1 (by linarith [Int.emod_nonneg (c - a) hn'.ne'])
      (by linarith [Int.emod_lt_of_pos (c - a) hn'])
    rw [e, diagrams_height_add_mul hn hZ] at h2
    exact h2.trans ((mem_minSet.mp hc).2 s)
  · intro h z _ _ _
    have h1 := (mem_minSet.mp h).2 z
    have e : a % n = a + (-(a / n)) * n := by
      have := Int.emod_add_mul_ediv a n
      linarith
    rwa [e, diagrams_height_add_mul hn hZ] at h1

end ResidualGrassmannian
