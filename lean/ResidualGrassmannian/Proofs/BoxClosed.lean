-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Proofs.Basic
public import ResidualGrassmannian.Proofs.Shifts

@[expose] public section

namespace ResidualGrassmannian

open Finset

variable {k n : ℕ} {Z T : Set ℤ} {X Y : Finset ℤ} {a b p q : ℤ}

theorem box_min_lt_n (hx : InBox k n X) : minZ X < n := by
  obtain ⟨c, hc, hxc⟩ := hx.meets
  exact hxc.trans_lt (mem_minSet.mp hc).1.2

theorem box_min_pair (ha : a ∈ minSet k n Z) (hb : b ∈ minSet k n T)
    (h : height k n T a - height k n T b ≤ height k n Z a - height k n Z b) :
    a ∈ minSet k n T ∧ b ∈ minSet k n Z := by
  obtain ⟨har, ha⟩ := mem_minSet.mp ha
  obtain ⟨hbr, hb⟩ := mem_minSet.mp hb
  have hab := ha b
  have hba := hb a
  exact ⟨mem_minSet.mpr ⟨har, fun t => (show height k n T a ≤ height k n T b by omega).trans (hb t)⟩,
    mem_minSet.mpr ⟨hbr, fun t => (show height k n Z b ≤ height k n Z a by omega).trans (ha t)⟩⟩

theorem box_diagram_swap (hz : IsPeriodicSet k n Z) (ht : T = exchange n Z p q)
    (hp : p ∈ Z) (hq : q ∉ Z) (a x y : ℤ)
    (hx : 0 ≤ x) (hxn : x < n) (hdx : (n : ℤ) ∣ x + a - p)
    (hy : 0 ≤ y) (hyn : y < n) (hdy : (n : ℤ) ∣ y + a - q) :
    x ∈ diagramAt n Z a ∧ y ∉ diagramAt n Z a ∧
      diagramAt n T a = insert y ((diagramAt n Z a).erase x) := by
  refine ⟨mem_diagramAt.mpr ⟨⟨hx, hxn⟩, (hz.mem_iff_of_dvd hdx).mpr hp⟩,
    fun h => hq ((hz.mem_iff_of_dvd hdy).mp (mem_diagramAt.mp h).2), ?_⟩
  ext r
  rw [mem_diagramAt, mem_insert, mem_erase, mem_diagramAt]
  by_cases hr : 0 ≤ r ∧ r < n
  · have heq (u t : ℤ) (hu : 0 ≤ u) (hun : u < n) (hd : (n : ℤ) ∣ u + a - t) :
        (n : ℤ) ∣ r + a - t ↔ r = u := by
      refine ⟨fun h => ?_, fun h => h.symm ▸ hd⟩
      have hdif := Int.dvd_sub h hd
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdif (by omega)
      omega
    rw [ht]
    simp only [exchange, Set.mem_ofPred_eq, heq x p hx hxn hdx, heq y q hy hyn hdy, hr,
      true_and, ne_eq, or_comm, and_comm]
  · have : r ≠ y := by omega
    simp [hr, this]

theorem box_endpoint (hz : IsPeriodicSet k n Z) (hp : p ∈ Z)
    (he : (n : ℤ) ∣ q - p) : exchange n Z p q = Z := by
  ext r
  have hd : (n : ℤ) ∣ r - q ↔ (n : ℤ) ∣ r - p := by
    constructor
    · intro h
      rw [show r - p = r - q + (q - p) by omega]
      exact Int.dvd_add h he
    · intro h
      rw [show r - q = r - p - (q - p) by omega]
      exact Int.dvd_sub h he
  simp only [exchange, Set.mem_ofPred_eq, hd]
  by_cases h : (n : ℤ) ∣ r - p
  · simp [h, (hz.mem_iff_of_dvd h).mpr hp]
  · simp [h]

theorem box_card (hx : IsConfig k n X) (hp : p ∈ X) (hq : q ∉ X) :
    (insert q (X.erase p)).card = k := by
  have hq' : q ∉ X.erase p := fun h => hq (mem_of_mem_erase h)
  have pos := card_pos.mpr (show X.Nonempty from ⟨p, hp⟩)
  rw [card_insert_of_notMem hq', card_erase_of_mem hp, ← hx.card]
  omega

theorem box_astar_no (hn : 0 < n) (hz : IsPeriodicSet k n Z) (ha : a ∈ minSet k n Z) :
    ¬ LexLT (diagramAt n Z a) (diagramAt n Z (aStar k n Z)) := by
  classical
  exact (mem_filter.mp (aStar_mem_minLexSet hn hz)).2 _ ha

theorem box_low_window (hk : 0 < k) (hx : InBox k n X) (hr : a ∈ lowSet k n X) : a + n ∈ X := by
  obtain ⟨ha, hal⟩ := mem_filter.mp hr
  have ha0 := (mem_minSet.mp ha).1.1
  have hn := box_min_lt_n hx
  exact (hx.config.mem_iff hk (by omega) (by omega)).mpr
    (((hx.config.gen_periodic (by omega)).periodic a).mpr (mem_of_mem_minSet hk ha))

theorem diagram_inBox_proof (hk : 0 < k) (hkn : k < n) {A : Finset ℤ} (hA : IsDiagram k n A) :
    InBox k n A := by
  have hc : IsConfig k n A := by
    refine ⟨hA.card, fun x hx y hy => ?_⟩
    have := (mem_Ico.mp (hA.subset hx)).1
    have := (mem_Ico.mp (hA.subset hy)).2
    omega
  have hn := hk.trans hkn
  have hz := hc.gen_periodic hn
  have hmin := mem_Ico.mp (hA.subset (minZ_mem (hc.nonempty hk)))
  obtain ⟨c, hmc⟩ := minSet_nonempty hn hz
  have hc0 := (mem_minSet.mp hmc).1.1
  have hcZ := mem_of_mem_minSet hk hmc
  refine ⟨hc, hmin.1, c, hmc, ?_⟩
  by_contra! hlt
  have hcn := (hc.mem_iff hk (show minZ A ≤ c + n by omega) (by omega)).mpr
    ((hz.periodic c).mpr hcZ)
  have := (mem_Ico.mp (hA.subset hcn)).2
  omega

theorem window_property_proof (hk : 0 < k) (hkn : k < n) {X : Finset ℤ} (hX : InBox k n X) :
    (∀ s ∈ gen n X, 0 ≤ s → s < minZ X → s + n ∈ X) ∧
      (IsHead k n X → aStar k n (gen n X) ≤ maxZ X - n ∧ (n : ℤ) ≤ maxZ X) := by
  have hz := hX.config.gen_periodic (hk.trans hkn)
  have hxn := box_min_lt_n hX
  have window (s : ℤ) (hs : s ∈ gen n X) (hs0 : 0 ≤ s) (hlt : s < minZ X) : s + n ∈ X :=
    (hX.config.mem_iff hk (by omega) (by omega)).mpr ((hz.periodic s).mpr hs)
  refine ⟨window, fun hh => ?_⟩
  have ha := aStar_mem_minSet (hk.trans hkn) hz
  have ha0 := (mem_minSet.mp ha).1.1
  have := le_maxZ (window _ (mem_of_mem_minSet hk ha) ha0 hh)
  omega

/-! ## Removing the maximum -/

theorem box_head_max_lt (he : HeadEdge k n X Y) :
    maxZ Y < maxZ X := by
  obtain ⟨v, _, hv, hvX, rfl⟩ := he.2
  have hh := maxZ_mem (show (insert v (X.erase (maxZ X))).Nonempty from ⟨v, mem_insert_self ..⟩)
  rcases mem_insert.mp hh with h | h
  · exact h.trans_lt hv
  · obtain ⟨hne, hm⟩ := mem_erase.mp h
    exact lt_of_le_of_ne (le_maxZ hm) hne

theorem box_head_config (hk : 0 < k) (hx : InBox k n X) (he : HeadEdge k n X Y) :
    IsConfig k n Y := by
  obtain ⟨v, hlo, hhi, hv, rfl⟩ := he.2
  have hm := maxZ_mem (hx.config.nonempty hk)
  refine ⟨box_card hx.config hm hv, fun x hx' y hy' => ?_⟩
  simp only [mem_insert, mem_erase] at hx' hy'
  rcases hx' with rfl | ⟨hxx, hxX⟩ <;> rcases hy' with rfl | ⟨hyy, hyX⟩
  · omega
  · have := le_maxZ hyX
    omega
  · have := hx.config.span _ hxX _ hm
    omega
  · exact hx.config.span _ hxX _ hyX

theorem box_head_min (hk : 0 < k) (hkn : k < n) (hx : InBox k n X) (he : HeadEdge k n X Y) :
    0 ≤ minZ Y ∧ minZ Y ≤ minZ X := by
  have hmax := ((window_property_proof hk hkn hx).2 he.1).2
  have hmin := box_min_lt_n hx
  have hmY := minZ_mem ((box_head_config hk hx he).nonempty hk)
  obtain ⟨v, hlo, _, _, rfl⟩ := he.2
  constructor
  · rcases mem_insert.mp hmY with hv | hx'
    · omega
    · exact hx.nonneg.trans (minZ_le (mem_of_mem_erase hx'))
  · exact minZ_le (mem_insert_of_mem (mem_erase.mpr
      ⟨by omega, minZ_mem (hx.config.nonempty hk)⟩))

/-- At an interior HEAD move the inserted point represents a new residue. -/
theorem box_head_fresh (hk : 0 < k) (hx : InBox k n X) {v : ℤ}
    (hlo : maxZ X - n < v) (hhi : v < maxZ X) (hv : v ∉ X) : v ∉ gen n X := by
  rintro ⟨x, hx', hd⟩
  have := hx.config.span _ hx' _ (maxZ_mem (hx.config.nonempty hk))
  have := le_maxZ hx'
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  exact hv ((show x = v by omega) ▸ hx')

/-- Compare a minimum in the old upper part of the window with a minimum in the
new lower part. The latter receives at least as large a height increment as the former.
Both points must therefore be global minima on both sides of the move. -/
theorem box_head_pair (hk : 0 < k) (hkn : k < n) (hx : InBox k n X)
    (he : HeadEdge k n X Y) {c s : ℤ} (hc : c ∈ minSet k n (gen n X))
    (hxc : minZ X ≤ c) (hs : s ∈ lowSet k n Y) :
    c ∈ minSet k n (gen n Y) ∧ s ∈ lowSet k n X := by
  have hn := hk.trans hkn
  have hz := hx.config.gen_periodic hn
  have hy := box_head_config hk hx he
  have ht := hy.gen_periodic hn
  have hmin := (box_head_min hk hkn hx he).2
  obtain ⟨hsM, hsy⟩ := mem_filter.mp hs
  suffices h : c ∈ minSet k n (gen n Y) ∧ s ∈ minSet k n (gen n X) from
    ⟨h.1, mem_filter.mpr ⟨h.2, hsy.trans_le hmin⟩⟩
  apply box_min_pair hc hsM
  obtain ⟨v, hvlo, hvhi, hv, heq⟩ := he.2
  have hm := maxZ_mem (hx.config.nonempty hk)
  have he' : gen n Y = exchange n (gen n X) (maxZ X) v := by
    rw [heq, gen_insert_erase hx.config hm]
  rcases hvlo.eq_or_lt with h | h
  · rw [he', box_endpoint hz (subset_gen hm) (show (n : ℤ) ∣ v - maxZ X by
      rw [show v - maxZ X = -(n : ℤ) by omega]; simp)]
  have hv' := box_head_fresh hk hx h hvhi hv
  have shift := (lemma_2_2_2_left_proof hkn hz (subset_gen hm) hv' hvhi (by omega)).2
  rw [← he'] at shift
  have hvY : v ∈ Y := by rw [heq]; exact mem_insert_self ..
  have hsyv := hsy.trans_le (minZ_le hvY)
  have hminn := box_min_lt_n hx
  have hs0 := (mem_minSet.mp hsM).1.1
  have hcn := (mem_minSet.mp hc).1.2
  have hxmax := hx.config.lt_minZ_add hk hm
  have hsY : s + n ∈ Y :=
    (hy.mem_iff hk (by omega) (by omega)).mpr ((ht.periodic s).mpr (mem_of_mem_minSet hk hsM))
  have hsmax := (le_maxZ hsY).trans_lt (box_head_max_lt he)
  rcases lt_or_ge v c with hvc | hvc
  · have hs' := shift (s+n) (by omega) (by omega)
    have hc' := shift c (by omega) (by omega)
    rw [ht.height_add hn, hz.height_add hn, ite_eq_left hsmax.le] at hs'
    split at hc' <;> omega
  · have hc' := shift (c+n) (by omega) (by omega)
    rw [ht.height_add hn, hz.height_add hn, ite_eq_right (by omega)] at hc'
    rcases lt_or_ge v (s+n) with hvs | hvs
    · have hs' := shift (s+n) (by omega) (by omega)
      rw [ht.height_add hn, hz.height_add hn] at hs'
      split at hs' <;> omega
    · have hs' := shift (s+n+n) (by omega) (by omega)
      rw [ht.height_add hn, ht.height_add hn, hz.height_add hn, hz.height_add hn] at hs'
      split at hs' <;> omega

theorem box_head_step (hk : 0 < k) (hkn : k < n) (hx : InBox k n X)
    (he : HeadEdge k n X Y) :
    InBox k n Y ∧ lowSet k n Y ⊆ lowSet k n X := by
  have hy := box_head_config hk hx he
  have ha := aStar_mem_minSet (hk.trans hkn) (hy.gen_periodic (hk.trans hkn))
  obtain ⟨hc, hcm, hxc⟩ := hx.meets
  obtain ⟨h0, hyx⟩ := box_head_min hk hkn hx he
  have pair {s : ℤ} (hs : s ∈ lowSet k n Y) := box_head_pair hk hkn hx he hcm hxc hs
  refine ⟨⟨hy, h0, ?_⟩, fun _ hs => (pair hs).2⟩
  rcases le_or_gt (minZ Y) (aStar k n (gen n Y)) with h | h
  · exact ⟨_, ha, h⟩
  · exact ⟨hc, (pair (mem_filter.mpr ⟨ha, h⟩)).1, hyx.trans hxc⟩

/-- If both minima survive a HEAD exchange, a new distinguished minimum above the
insertion would contradict the right-shift comparison of the two diagrams. -/
private theorem box_head_lex (hz : IsPeriodicSet k n Z)
    (ht : T = exchange n Z p q) (hp : p ∈ Z) (hq : q ∉ Z)
    (ha0 : 0 ≤ a) (hap : a < p - n) (hpq : p - n < q) (hqb : q < b) (hbn : b < n)
    (hlex : diagramAt n Z a = diagramAt n Z b ∨ LexLT (diagramAt n Z a) (diagramAt n Z b)) :
    LexLT (diagramAt n T a) (diagramAt n T b) := by
  obtain ⟨hpa, hqa, hA⟩ := box_diagram_swap hz ht hp hq a (p-n-a) (q-a)
    (by omega) (by omega) (by rw [show p-n-a+a-p = -(n : ℤ) by omega]; simp)
    (by omega) (by omega) (by rw [show q-a+a-q = 0 by omega]; simp)
  obtain ⟨hpb, hqb', hB⟩ := box_diagram_swap hz ht hp hq b (p-b) (q+n-b)
    (by omega) (by omega) (by rw [show p-b+b-p = 0 by omega]; simp)
    (by omega) (by omega) (by rw [show q+n-b+b-q = n by omega])
  rw [hA, hB]
  exact lemma_2_2_3_right_proof hpa hqa hpb hqb' hlex (by omega) (by omega) (by omega)

/-- A HEAD step which inserts below the old minimum cannot produce a TAIL. -/
theorem box_head_tail_min (hk : 0 < k) (hkn : k < n) (hx : InBox k n X)
    (he : HeadEdge k n X Y) (htail : IsTail k n Y) : minZ Y = minZ X := by
  have hn := hk.trans hkn
  have hz := hx.config.gen_periodic hn
  have hy := (box_head_step hk hkn hx he).1
  have ht := hy.config.gen_periodic hn
  have hmin := (box_head_min hk hkn hx he).2
  refine hmin.eq_or_lt.resolve_right fun hlt => ?_
  have hmax := maxZ_mem (hx.config.nonempty hk)
  have hmax' := box_head_max_lt he
  obtain ⟨v, hlo, hhi, hv, heq⟩ := he.2
  have hex : gen n Y = exchange n (gen n X) (maxZ X) v := by
    rw [heq, gen_insert_erase hx.config hmax]
  have hminY : minZ Y = v := by
    have hm := minZ_mem (hy.config.nonempty hk)
    have hm : minZ Y ∈ insert v (X.erase (maxZ X)) := by rw [← heq]; exact hm
    rcases mem_insert.mp hm with h | h
    · exact h
    · exact (hlt.not_ge (minZ_le (mem_of_mem_erase h))).elim
  let a := aStar k n (gen n X)
  let b := aStar k n (gen n Y)
  have ha : a ∈ minSet k n (gen n X) := aStar_mem_minSet hn hz
  have hb : b ∈ minSet k n (gen n Y) := aStar_mem_minSet hn ht
  have ha0 := (mem_minSet.mp ha).1.1
  have hbn := (mem_minSet.mp hb).1.2
  have hav : a ≤ maxZ X - n := ((window_property_proof hk hkn hx).2 he.1).1
  have hvb : v < b := hminY ▸ htail
  rcases hlo.eq_or_lt with h | h
  · have hgen : gen n Y = gen n X := by
      rw [hex, box_endpoint hz (subset_gen hmax) (show (n : ℤ) ∣ v - maxZ X by
        rw [show v - maxZ X = -(n : ℤ) by omega]; simp)]
    have hab : a = b := by unfold a b; rw [hgen]
    omega
  have hv' := box_head_fresh hk hx h hhi hv
  have hshift := (lemma_2_2_2_left_proof hkn hz (subset_gen hmax) hv' hhi (by omega)).2
  rw [← hex] at hshift
  have hminn := box_min_lt_n hx
  have hsa := hshift (a+n) (by omega) (by omega)
  have hsb := hshift b (by omega) (by omega)
  rw [ht.height_add hn, hz.height_add hn, ite_eq_left (by omega)] at hsa
  rw [ite_eq_left (by omega)] at hsb
  obtain ⟨ha', hb'⟩ := box_min_pair ha hb (by omega)
  have haxy := le_maxZ (box_low_window hk hy (mem_filter.mpr ⟨ha', by omega⟩))
  have hlex := box_head_lex hz hex (subset_gen hmax) hv' ha0 (by omega)
    h hvb hbn (aStar_lex hn hz hb')
  exact box_astar_no hn ht ha' hlex

/-! ## Tail edges -/

theorem box_tail_bounds (hk : 0 < k) (hx : InBox k n X) {z y : ℤ}
    (hz : minZ X < z) (hy : y ∈ insert z (X.erase (minZ X))) :
    minZ X < y ∧ (y = z ∨ y < minZ X + n) := by
  rcases mem_insert.mp hy with rfl | hy
  · exact ⟨hz, Or.inl rfl⟩
  obtain ⟨hne, hym⟩ := mem_erase.mp hy
  exact ⟨lt_of_le_of_ne (minZ_le hym) (Ne.symm hne), Or.inr (hx.config.lt_minZ_add hk hym)⟩

theorem box_tail_config (hk : 0 < k) (hx : InBox k n X) (he : TailEdge k n X Y) :
    IsConfig k n Y := by
  obtain ⟨_, z, hz, hzn, hzx, rfl⟩ := he
  refine ⟨box_card hx.config (minZ_mem (hx.config.nonempty hk)) hzx, ?_⟩
  intro x hxx y hyy
  have h1 := (box_tail_bounds hk hx hz hxx).1
  have h2 := (box_tail_bounds hk hx hz hyy).2
  omega

/-- Every tail edge strictly increases the minimum. -/
theorem box_tail_min_lt (hk : 0 < k) (hx : InBox k n X) (he : TailEdge k n X Y) :
    minZ X < minZ Y := by
  have hy := minZ_mem ((box_tail_config hk hx he).nonempty hk)
  obtain ⟨_, z, hz, _, _, rfl⟩ := he
  exact (box_tail_bounds hk hx hz hy).1

/-- In the period after `p`, the old minimum `a` precedes `b + n`. The exchange therefore
lowers the height at `a` at least as much as at `b + n`. Since `b` is a new minimum, both
points must be minima before and after the exchange, and the two drops must agree. -/
theorem box_tail_transfer (hkn : k < n) (hz : IsPeriodicSet k n Z)
    (ht : T = exchange n Z p q) (hp : p ∈ Z) (hq : q ∉ Z) (hpq : p < q) (hqn : q < p + n)
    (ha : a ∈ minSet k n Z) (hb : b ∈ minSet k n T) (hbp : b < p) (hpa : p < a) :
    a ∈ minSet k n T ∧ b ∈ minSet k n Z ∧ (a ≤ q → b + n ≤ q) := by
  have hn : 0 < n := Nat.zero_lt_of_lt hkn
  have han := (mem_minSet.mp ha).1.2
  have hb0 := (mem_minSet.mp hb).1.1
  have hs := lemma_2_2_2_right_proof hkn hz hp hq hpq hqn
  rw [← ht] at hs
  have hA := hs.2 a (by omega) (by omega)
  have hB := hs.2 (b + n) (by omega) (by omega)
  rw [hs.1.height_add hn, hz.height_add hn] at hB
  have hdiff :
      height k n T a - height k n T b ≤ height k n Z a - height k n Z b ∧
      (a ≤ q → b + n ≤ q) := by
    have ha' := (mem_minSet.mp ha).2 b
    have hb' := (mem_minSet.mp hb).2 a
    split at hA <;> split at hB <;> omega
  obtain ⟨ha', hb'⟩ := box_min_pair ha hb hdiff.1
  exact ⟨ha', hb', hdiff.2⟩

/-- If the move reaches both minima, the left shift preserves their strict diagram order. -/
theorem box_tail_shift (hz : IsPeriodicSet k n Z) (ht : T = exchange n Z p q)
    (hp : p ∈ Z) (hq : q ∉ Z) (hqn : q < p + n)
    (hb0 : 0 ≤ b) (hbp : b < p) (hpa : p < a) (han : a < n) (hbq : b + n ≤ q)
    (hab : LexLT (diagramAt n Z a) (diagramAt n Z b)) :
    LexLT (diagramAt n T a) (diagramAt n T b) := by
  obtain ⟨hpA, hqA, hA⟩ := box_diagram_swap hz ht hp hq a (p + n - a) (q - a)
    (by omega) (by omega)
    (by rw [show p + (n : ℤ) - a + a - p = n by omega])
    (by omega) (by omega) (by rw [sub_add_cancel, sub_self]; exact dvd_zero _)
  obtain ⟨hpB, hqB, hB⟩ := box_diagram_swap hz ht hp hq b (p - b) (q - n - b)
    (by omega) (by omega) (by rw [sub_add_cancel, sub_self]; exact dvd_zero _)
    (by omega) (by omega)
    (by rw [show q - (n : ℤ) - b + b - q = 0 - (n : ℤ) by omega]
        exact Int.dvd_sub (dvd_zero _) (dvd_refl _))
  rw [hA, hB]
  exact lemma_2_2_3_left_proof hpA hqA hpB hqB hab (by omega) (by omega) (by omega)

/-- Low minima below the deleted point persist backwards. At a HEAD target, the old
distinguished minimum is still a minimum above the new starting point, and the inserted
point is strictly below that distinguished minimum. -/
theorem box_tail_transition (hk : 0 < k) (hkn : k < n) (hx : InBox k n X)
    (he : TailEdge k n X Y) :
    (∀ r ∈ lowSet k n Y, r < minZ X → r ∈ lowSet k n X) ∧
    (IsHead k n Y →
      aStar k n (gen n X) ∈ minSet k n (gen n Y) ∧ minZ Y ≤ aStar k n (gen n X) ∧
        ∃ z ∈ Y, minZ X < z ∧ z < aStar k n (gen n X) ∧ z ∉ X) := by
  have hn := hk.trans hkn
  have hy := box_tail_config hk hx he
  have hX := hx.config.gen_periodic hn
  have hY := hy.gen_periodic hn
  have hu := minZ_mem (hx.config.nonempty hk)
  have huZ : minZ X ∈ gen n X := subset_gen hu
  obtain ⟨htail, z, hz, hzn, hzx, hxy⟩ := he
  let a := aStar k n (gen n X)
  have hua : minZ X < a := htail
  have ha : a ∈ minSet k n (gen n X) := aStar_mem_minSet hn hX
  have han : a < n := (mem_minSet.mp ha).1.2
  have hu0 := hx.nonneg
  have haX : a ∈ X :=
    (hx.config.mem_iff hk hua.le (by omega)).mpr (mem_of_mem_minSet hk ha)
  have hya : minZ Y ≤ a := by
    apply minZ_le
    rw [hxy]
    exact mem_insert_of_mem (mem_erase.mpr ⟨hua.ne', haX⟩)
  have ht : gen n Y = exchange n (gen n X) (minZ X) z := by
    rw [hxy, gen_insert_erase hx.config hu]
  -- At the endpoint the periodic set is unchanged.
  rcases hzn.eq_or_lt with heq | hlt
  · have hd : (n : ℤ) ∣ z - minZ X := by rw [heq, add_sub_cancel_left]
    have hgen : gen n Y = gen n X := ht.trans (box_endpoint hX huZ hd)
    constructor
    · intro r hr hru
      have hrY := (mem_filter.mp hr).1
      rw [hgen] at hrY
      exact mem_filter.mpr ⟨hrY, hru⟩
    · intro hh
      unfold IsHead at hh
      rw [hgen] at hh
      exact (not_lt_of_ge hya hh).elim
  have hzZ : z ∉ gen n X := fun h => hzx ((hx.config.mem_iff hk hz.le hlt).mpr h)
  constructor
  · intro r hr hru
    have hrY := (mem_filter.mp hr).1
    have hpair := box_tail_transfer hkn hX ht huZ hzZ hz hlt ha hrY hru hua
    exact mem_filter.mpr ⟨hpair.2.1, hru⟩
  intro hh
  let b := aStar k n (gen n Y)
  have hby : b < minZ Y := hh
  have hb : b ∈ minSet k n (gen n Y) := aStar_mem_minSet hn hY
  have hb0 : 0 ≤ b := (mem_minSet.mp hb).1.1
  -- The new configuration lies strictly between the deleted point and its next lift.
  have hbu : b < minZ X := by
    by_contra! hub
    have hbn : b + n ∈ Y :=
      (hy.mem_iff hk (by omega) (by omega)).mpr ((hY.periodic b).mpr (mem_of_mem_minSet hk hb))
    rw [hxy] at hbn
    have hbound := (box_tail_bounds hk hx hz hbn).2
    omega
  obtain ⟨haY, hbX, hreach⟩ := box_tail_transfer hkn hX ht huZ hzZ hz hlt ha hb hbu hua
  have hzy : z ∈ Y := hxy.symm ▸ mem_insert_self z _
  refine ⟨haY, hya, z, hzy, hz, ?_, hzx⟩
  by_contra! haz
  have hab := aStar_lex_strict hn hX hbX (hbu.trans hua)
  exact box_astar_no hn hY haY
    (box_tail_shift hX ht huZ hzZ hlt hb0 hbu hua han (hreach haz) hab)

/-- A tail edge ending at a head inserts a new point below `n`. -/
theorem box_tail_head_insert (hk : 0 < k) (hkn : k < n) (hx : InBox k n X)
    (he : TailEdge k n X Y) (hh : IsHead k n Y) :
    ∃ z ∈ Y, minZ X < z ∧ z < n ∧ z ∉ X := by
  obtain ⟨ha, _, z, hzy, huz, hza, hzx⟩ := (box_tail_transition hk hkn hx he).2 hh
  exact ⟨z, hzy, huz, hza.trans (mem_minSet.mp ha).1.2, hzx⟩

/-- A tail edge stays in the box and creates no low minima below the deleted point. -/
theorem box_tail_step (hk : 0 < k) (hkn : k < n) (hx : InBox k n X) (he : TailEdge k n X Y) :
    InBox k n Y ∧ ∀ r ∈ lowSet k n Y, r < minZ X → r ∈ lowSet k n X := by
  have hy := box_tail_config hk hx he
  obtain ⟨hlow, hhead⟩ := box_tail_transition hk hkn hx he
  refine ⟨⟨hy, hx.nonneg.trans (box_tail_min_lt hk hx he).le, ?_⟩, hlow⟩
  by_cases hh : IsHead k n Y
  · obtain ⟨ha, hya, _⟩ := hhead hh
    exact ⟨_, ha, hya⟩
  · have hn := hk.trans hkn
    exact ⟨_, aStar_mem_minSet hn (hy.gen_periodic hn), le_of_not_gt hh⟩

/-- Theorem 2.3(1): the invariant box is closed under all edges of the reduction graph. -/
theorem thm_2_3_1_proof (hk : 0 < k) (hkn : k < n) {X Y : Finset ℤ} (hX : InBox k n X)
    (hXY : Edge k n X Y) : InBox k n Y := by
  rcases hXY with h | h
  · exact (box_tail_step hk hkn hX h).1
  · exact (box_head_step hk hkn hX h).1

/-- Theorem 2.3(2) for HEAD edges: `L(Y) ⊆ L(X)`. -/
theorem thm_2_3_2_head_proof (hk : 0 < k) (hkn : k < n) {X Y : Finset ℤ} (hX : InBox k n X)
    (hXY : HeadEdge k n X Y) : lowSet k n Y ⊆ lowSet k n X := by
  exact (box_head_step hk hkn hX hXY).2

/-- Theorem 2.3(2) for TAIL edges: `L(Y) ∩ [0, min X - 1] ⊆ L(X)`. -/
theorem thm_2_3_2_tail_proof (hk : 0 < k) (hkn : k < n) {X Y : Finset ℤ} (hX : InBox k n X)
    (hXY : TailEdge k n X Y) :
    (lowSet k n Y).filter (· < minZ X) ⊆ lowSet k n X := by
  intro r hr
  obtain ⟨hr, hlt⟩ := mem_filter.mp hr
  exact (box_tail_step hk hkn hX hXY).2 r hr hlt

end ResidualGrassmannian
