-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Defs.Graph
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Basic facts on counts, heights, windows and the lexicographic order
-/

@[expose] public section

namespace ResidualGrassmannian

open Finset

variable {k n : ℕ} {Z : Set ℤ}

/-! ## Counting -/

theorem count_nonneg (Z : Set ℤ) (a b : ℤ) : 0 ≤ count Z a b := by
  unfold count
  exact Int.natCast_nonneg _

/-- The count over an empty interval vanishes. -/
theorem basic_count_of_le (Z : Set ℤ) {a b : ℤ} (hba : b ≤ a) : count Z a b = 0 := by
  unfold count
  rw [Finset.Ico_eq_empty (by omega)]
  simp

theorem count_self (Z : Set ℤ) (a : ℤ) : count Z a a = 0 :=
  basic_count_of_le Z le_rfl

theorem count_add (Z : Set ℤ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    count Z a c = count Z a b + count Z b c := by
  classical
  unfold count
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union, Finset.card_union_of_disjoint]
  · push_cast
    rfl
  · exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

open scoped Classical in
/-- The count over a single position. -/
theorem basic_count_single (Z : Set ℤ) (b : ℤ) :
    count Z b (b + 1) = if b ∈ Z then 1 else 0 := by
  have hIco : Finset.Ico b (b + 1) = {b} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  unfold count
  rw [hIco, Finset.filter_singleton]
  split_ifs <;> simp

open scoped Classical in
theorem count_succ (Z : Set ℤ) {a b : ℤ} (hab : a ≤ b) :
    count Z a (b + 1) = count Z a b + if b ∈ Z then 1 else 0 := by
  rw [count_add Z hab (by omega : b ≤ b + 1), basic_count_single]

theorem count_le (Z : Set ℤ) {a b : ℤ} (hab : a ≤ b) : count Z a b ≤ b - a := by
  classical
  unfold count
  have h := Finset.card_filter_le (Finset.Ico a b) (fun r => r ∈ Z)
  rw [Int.card_Ico] at h
  have h' : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  rw [← h']
  exact_mod_cast h

/-- Monotonicity of the filtered intervals behind `count_mono_set`. -/
theorem basic_filter_subset {Z Z' : Set ℤ} {a b : ℤ} [DecidablePred (· ∈ Z)]
    [DecidablePred (· ∈ Z')] (h : ∀ r, a ≤ r → r < b → r ∈ Z → r ∈ Z') :
    (Finset.Ico a b).filter (· ∈ Z) ⊆ (Finset.Ico a b).filter (· ∈ Z') := by
  intro r hr
  rw [Finset.mem_filter, Finset.mem_Ico] at hr ⊢
  exact ⟨hr.1, h r hr.1.1 hr.1.2 hr.2⟩

theorem count_mono_set {Z Z' : Set ℤ} {a b : ℤ} (h : ∀ r, a ≤ r → r < b → r ∈ Z → r ∈ Z') :
    count Z a b ≤ count Z' a b := by
  classical
  unfold count
  exact_mod_cast Finset.card_le_card (basic_filter_subset h)

theorem count_congr {Z Z' : Set ℤ} {a b : ℤ} (h : ∀ r, a ≤ r → r < b → (r ∈ Z ↔ r ∈ Z')) :
    count Z a b = count Z' a b :=
  le_antisymm (count_mono_set fun r h1 h2 => (h r h1 h2).1)
    (count_mono_set fun r h1 h2 => (h r h1 h2).2)

/-- Two nested sets with the same count on `[a, b)` agree there. -/
theorem eq_of_count_eq {Z Z' : Set ℤ} {a b : ℤ} (h : ∀ r, a ≤ r → r < b → r ∈ Z → r ∈ Z')
    (hc : count Z a b = count Z' a b) : ∀ r, a ≤ r → r < b → (r ∈ Z ↔ r ∈ Z') := by
  classical
  intro r h1 h2
  refine ⟨h r h1 h2, fun hr => ?_⟩
  unfold count at hc
  have heq := Finset.eq_of_subset_of_card_le (basic_filter_subset h)
    (le_of_eq (by exact_mod_cast hc.symm))
  have hmem : r ∈ (Finset.Ico a b).filter (· ∈ Z') := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨h1, h2⟩, hr⟩
  rw [← heq, Finset.mem_filter] at hmem
  exact hmem.2

theorem count_shift (Z : Set ℤ) {p : ℤ} (hp : ∀ r, r + p ∈ Z ↔ r ∈ Z) (a b : ℤ) :
    count Z (a + p) (b + p) = count Z a b := by
  classical
  unfold count
  congr 1
  symm
  refine Finset.card_bij (fun r _ => r + p) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_Ico] at hr ⊢
    exact ⟨by omega, (hp r).2 hr.2⟩
  · intro r _ s _ hrs
    exact add_right_cancel hrs
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_Ico] at hr
    refine ⟨r - p, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨by omega, (hp (r - p)).1 ?_⟩
    rw [sub_add_cancel]
    exact hr.2

/-- Membership is invariant under all multiples of a period. -/
theorem basic_mem_add_mul {p : ℤ} (hp : ∀ r, r + p ∈ Z ↔ r ∈ Z) (r j : ℤ) :
    r + j * p ∈ Z ↔ r ∈ Z := by
  have hper : Function.Periodic (fun r : ℤ => r ∈ Z) p := fun r => propext (hp r)
  have h := hper.int_mul j r
  rw [Int.cast_id] at h
  exact iff_of_eq h

/-- The count over a window of length one period does not depend on the window. -/
theorem basic_count_window (hp : ∀ r : ℤ, r + n ∈ Z ↔ r ∈ Z) (a : ℤ) :
    count Z a (a + n) = count Z 0 n := by
  classical
  have step : ∀ b : ℤ, count Z (b + 1) (b + 1 + n) = count Z b (b + n) := by
    intro b
    have h1 := count_add Z (by omega : b ≤ b + 1) (by omega : b + 1 ≤ b + 1 + (n : ℤ))
    have h2 := count_add Z (by omega : b ≤ b + (n : ℤ)) (by omega : b + (n : ℤ) ≤ b + n + 1)
    have h3 := count_shift Z hp b (b + 1)
    rw [show b + 1 + (n : ℤ) = b + n + 1 by ring] at h1 h3 ⊢
    omega
  induction a using Int.induction_on with
  | zero => rw [zero_add]
  | succ i ih => rw [step, ih]
  | pred i ih =>
    have h := step (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h
    rw [← h, ih]

theorem IsPeriodicSet.count_window (hZ : IsPeriodicSet k n Z) (a : ℤ) :
    count Z a (a + n) = k := by
  rw [basic_count_window hZ.periodic, hZ.card]

theorem IsPeriodicSet.mem_add_mul (hZ : IsPeriodicSet k n Z) (r j : ℤ) :
    r + j * n ∈ Z ↔ r ∈ Z :=
  basic_mem_add_mul hZ.periodic r j

theorem IsPeriodicSet.mem_iff_of_dvd (hZ : IsPeriodicSet k n Z) {r s : ℤ}
    (h : (n : ℤ) ∣ r - s) : r ∈ Z ↔ s ∈ Z := by
  obtain ⟨j, hj⟩ := h
  have hr : r = s + j * n := by
    rw [mul_comm j, ← hj]
    ring
  rw [hr]
  exact hZ.mem_add_mul s j

/-! ## Heights -/

@[simp] theorem height_zero (k n : ℕ) (Z : Set ℤ) : height k n Z 0 = 0 := by
  unfold height
  ring

theorem height_sub (k n : ℕ) (Z : Set ℤ) {r s : ℤ} (hrs : r ≤ s) :
    height k n Z s - height k n Z r = n * count Z r s - k * (s - r) := by
  have key : count Z 0 s - count Z s 0 - (count Z 0 r - count Z r 0) = count Z r s := by
    rcases le_total 0 r with hr | hr
    · have h1 := count_add Z hr hrs
      have h2 := basic_count_of_le Z hr
      have h3 := basic_count_of_le Z (hr.trans hrs)
      omega
    · rcases le_total 0 s with hs | hs
      · have h1 := count_add Z hr hs
        have h2 := basic_count_of_le Z hr
        have h3 := basic_count_of_le Z hs
        omega
      · have h1 := count_add Z hrs hs
        have h2 := basic_count_of_le Z hr
        have h3 := basic_count_of_le Z hs
        omega
  unfold height
  rw [← key]
  ring

theorem height_succ_mem (k n : ℕ) {Z : Set ℤ} {r : ℤ} (hr : r ∈ Z) :
    height k n Z (r + 1) = height k n Z r + (n - k) := by
  classical
  have h := height_sub k n Z (by omega : r ≤ r + 1)
  rw [basic_count_single, ite_eq_left hr] at h
  linarith

theorem height_succ_notMem (k n : ℕ) {Z : Set ℤ} {r : ℤ} (hr : r ∉ Z) :
    height k n Z (r + 1) = height k n Z r - k := by
  classical
  have h := height_sub k n Z (by omega : r ≤ r + 1)
  rw [basic_count_single, ite_eq_right hr] at h
  linarith

/-- The count over `m` consecutive periods is `m` times the count over one period. -/
theorem basic_count_mul {p : ℕ} (hp : ∀ r : ℤ, r + p ∈ Z ↔ r ∈ Z) (r : ℤ) (m : ℕ) :
    count Z r (r + m * p) = m * count Z r (r + p) := by
  induction m with
  | zero => simp [count_self]
  | succ i ih =>
    have hip : (0 : ℤ) ≤ (i : ℤ) * p := by positivity
    have h1 := count_add Z (by omega : r ≤ r + (i : ℤ) * p)
      (by omega : r + (i : ℤ) * p ≤ r + (i : ℤ) * p + p)
    have h2 := count_shift Z (fun s => basic_mem_add_mul hp s i) r (r + p)
    rw [show r + (p : ℤ) + (i : ℤ) * p = r + (i : ℤ) * p + p by ring] at h2
    rw [show r + ((i + 1 : ℕ) : ℤ) * p = r + (i : ℤ) * p + p by push_cast; ring, h1, h2, ih]
    push_cast
    ring

/-- The height is periodic with every period `p > 0` of `Z` that divides `n`. -/
theorem IsPeriodicSet.height_add_period (hn : 0 < n) (hZ : IsPeriodicSet k n Z) {p : ℕ}
    (hpn : p ∣ n) (hp : ∀ r : ℤ, r + p ∈ Z ↔ r ∈ Z) (r : ℤ) :
    height k n Z (r + p) = height k n Z r := by
  obtain ⟨m, hm⟩ := hpn
  have hm' : (n : ℤ) = m * p := by
    rw [hm]
    push_cast
    ring
  have h1 := height_sub k n Z (by omega : r ≤ r + (p : ℤ))
  have h2 := basic_count_mul hp r m
  rw [← hm', hZ.count_window] at h2
  have h3 : (n : ℤ) * count Z r (r + p) = k * p := by
    rw [h2, hm']
    ring
  rw [h3] at h1
  linarith

theorem IsPeriodicSet.height_add (hn : 0 < n) (hZ : IsPeriodicSet k n Z) (r : ℤ) :
    height k n Z (r + n) = height k n Z r :=
  hZ.height_add_period hn dvd_rfl hZ.periodic r

/-- The height depends only on the residue class modulo `n`. -/
theorem basic_height_emod (hn : 0 < n) (hZ : IsPeriodicSet k n Z) (r : ℤ) :
    height k n Z (r % n) = height k n Z r := by
  have hper : Function.Periodic (height k n Z) n := hZ.height_add hn
  have h := hper.int_mul (r / n) (r % n)
  rw [Int.cast_id, mul_comm, Int.emod_add_mul_ediv] at h
  exact h.symm

/-! ## Global minima -/

theorem mem_minSet {r : ℤ} :
    r ∈ minSet k n Z ↔ (0 ≤ r ∧ r < n) ∧ ∀ s, height k n Z r ≤ height k n Z s := by
  classical
  unfold minSet
  rw [Finset.mem_filter, Finset.mem_Ico]

/-- Any integer at which the height is globally minimal gives an element of `minSet` mod `n`. -/
theorem emod_mem_minSet (hn : 0 < n) (hZ : IsPeriodicSet k n Z) {r : ℤ}
    (hr : ∀ s, height k n Z r ≤ height k n Z s) : r % n ∈ minSet k n Z := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  rw [mem_minSet, basic_height_emod hn hZ]
  exact ⟨⟨Int.emod_nonneg r hn'.ne', Int.emod_lt_of_pos r hn'⟩, hr⟩

theorem minSet_nonempty (hn : 0 < n) (hZ : IsPeriodicSet k n Z) : (minSet k n Z).Nonempty := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image (Finset.Ico 0 (n : ℤ)) (height k n Z)
    ⟨0, Finset.mem_Ico.2 ⟨le_rfl, hn'⟩⟩
  refine ⟨r, mem_minSet.2 ⟨Finset.mem_Ico.1 hr, fun s => ?_⟩⟩
  rw [← basic_height_emod hn hZ s]
  exact hmin _ (Finset.mem_Ico.2 ⟨Int.emod_nonneg s hn'.ne', Int.emod_lt_of_pos s hn'⟩)

theorem mem_of_mem_minSet (hk : 0 < k) {r : ℤ} (hr : r ∈ minSet k n Z) : r ∈ Z := by
  by_contra hrZ
  have h1 := (mem_minSet.1 hr).2 (r + 1)
  rw [height_succ_notMem k n hrZ] at h1
  omega

/-- The position just before a global minimum is not in `Z`. -/
theorem pred_notMem_of_mem_minSet (hkn : k < n) {r : ℤ} (hr : r ∈ minSet k n Z) :
    r - 1 ∉ Z := by
  intro hrZ
  have h1 := (mem_minSet.1 hr).2 (r - 1)
  have h2 := height_succ_mem k n hrZ
  rw [sub_add_cancel] at h2
  omega

/-- `count` between two global minima. -/
theorem count_of_mem_minSet {r s : ℤ} (hr : r ∈ minSet k n Z) (hs : s ∈ minSet k n Z)
    (hrs : r ≤ s) : (n : ℤ) * count Z r s = k * (s - r) := by
  have h1 := (mem_minSet.1 hr).2 s
  have h2 := (mem_minSet.1 hs).2 r
  have h3 := height_sub k n Z hrs
  linarith

/-! ## Minimum and maximum of a finite set of integers -/

theorem minZ_mem {X : Finset ℤ} (hX : X.Nonempty) : minZ X ∈ X :=
  hX.csInf_mem

theorem minZ_le {X : Finset ℤ} {x : ℤ} (hx : x ∈ X) : minZ X ≤ x :=
  csInf_le X.bddBelow (Finset.mem_coe.2 hx)

theorem minZ_eq {X : Finset ℤ} {m : ℤ} (hm : m ∈ X) (h : ∀ x ∈ X, m ≤ x) : minZ X = m :=
  le_antisymm (minZ_le hm) (h _ (minZ_mem ⟨m, hm⟩))

theorem maxZ_mem {X : Finset ℤ} (hX : X.Nonempty) : maxZ X ∈ X :=
  hX.csSup_mem

theorem le_maxZ {X : Finset ℤ} {x : ℤ} (hx : x ∈ X) : x ≤ maxZ X :=
  le_csSup X.bddAbove (Finset.mem_coe.2 hx)

theorem maxZ_eq {X : Finset ℤ} {m : ℤ} (hm : m ∈ X) (h : ∀ x ∈ X, x ≤ m) : maxZ X = m :=
  le_antisymm (h _ (maxZ_mem ⟨m, hm⟩)) (le_maxZ hm)

/-! ## Windows and generated periodic sets -/

theorem mem_window {a r : ℤ} : r ∈ window n Z a ↔ (a ≤ r ∧ r < a + n) ∧ r ∈ Z := by
  classical
  unfold window
  rw [Finset.mem_filter, Finset.mem_Ico]

theorem mem_translate {X : Finset ℤ} {t r : ℤ} : r ∈ translate X t ↔ r - t ∈ X := by
  unfold translate
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [add_sub_cancel_right]
  · intro h
    exact ⟨r - t, h, sub_add_cancel r t⟩

theorem mem_diagramAt {a r : ℤ} :
    r ∈ diagramAt n Z a ↔ (0 ≤ r ∧ r < n) ∧ r + a ∈ Z := by
  unfold diagramAt
  rw [mem_translate, mem_window, sub_neg_eq_add]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

theorem mem_gen {X : Finset ℤ} {r : ℤ} : r ∈ gen n X ↔ ∃ x ∈ X, (n : ℤ) ∣ r - x :=
  Iff.rfl

theorem subset_gen {X : Finset ℤ} {x : ℤ} (hx : x ∈ X) : x ∈ gen n X :=
  mem_gen.2 ⟨x, hx, by rw [sub_self]; exact dvd_zero _⟩

theorem IsConfig.nonempty (hk : 0 < k) {X : Finset ℤ} (hX : IsConfig k n X) : X.Nonempty := by
  rw [← Finset.card_pos, hX.card]
  exact hk

/-- Two integers that are congruent mod `n` and less than `n` apart are equal. -/
theorem basic_eq_of_dvd {x y : ℤ} (h : (n : ℤ) ∣ x - y) (h1 : x - y < n) (h2 : y - x < n) :
    x = y := by
  have h0 := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, h1⟩)
  omega

theorem IsConfig.gen_periodic (hn : 0 < n) {X : Finset ℤ} (hX : IsConfig k n X) :
    IsPeriodicSet k n (gen n X) := by
  classical
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨fun r => ?_, ?_⟩
  · rw [mem_gen, mem_gen]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    rw [show r + (n : ℤ) - x = r - x + n by ring]
    exact dvd_add_self_right
  · have himage : (Finset.Ico 0 (n : ℤ)).filter (· ∈ gen n X) = X.image (· % (n : ℤ)) := by
      ext r
      rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, mem_gen]
      constructor
      · rintro ⟨⟨h1, h2⟩, x, hx, hdvd⟩
        refine ⟨x, hx, ?_⟩
        rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd hdvd)]
        exact Int.emod_eq_of_lt h1 h2
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨Int.emod_nonneg x hn'.ne', Int.emod_lt_of_pos x hn'⟩, x, hx, ?_⟩
        refine ⟨-(x / n), ?_⟩
        have h := Int.emod_add_mul_ediv x n
        linarith
    have hinj : Set.InjOn (· % (n : ℤ)) (X : Set ℤ) := by
      intro x hx y hy hxy
      exact basic_eq_of_dvd
        (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hxy))
        (hX.span y hy x hx) (hX.span x hx y hy)
    unfold count
    rw [← hX.card, ← Finset.card_image_of_injOn hinj, ← himage]

theorem IsConfig.lt_minZ_add {X : Finset ℤ} (hX : IsConfig k n X) (hk : 0 < k) {x : ℤ}
    (hx : x ∈ X) : x < minZ X + n := by
  have h := hX.span _ (minZ_mem (hX.nonempty hk)) x hx
  omega

/-- Inside its own window, a configuration is the trace of its periodic set. -/
theorem IsConfig.mem_iff {X : Finset ℤ} (hX : IsConfig k n X) (hk : 0 < k) {r : ℤ}
    (h1 : minZ X ≤ r) (h2 : r < minZ X + n) : r ∈ X ↔ r ∈ gen n X := by
  refine ⟨subset_gen, ?_⟩
  rintro ⟨x, hx, hdvd⟩
  have h3 := minZ_le hx
  have h4 := hX.lt_minZ_add hk hx
  rw [basic_eq_of_dvd hdvd (by omega) (by omega)]
  exact hx

theorem IsPeriodicSet.window_config (hZ : IsPeriodicSet k n Z) (a : ℤ) :
    IsConfig k n (window n Z a) := by
  refine ⟨?_, fun x hx y hy => ?_⟩
  · have h := hZ.count_window a
    unfold count at h
    unfold window
    exact_mod_cast h
  · have h1 := (mem_window.1 hx).1
    have h2 := (mem_window.1 hy).1
    omega

theorem IsPeriodicSet.gen_window (hn : 0 < n) (hZ : IsPeriodicSet k n Z) (a : ℤ) :
    gen n (window n Z a) = Z := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  ext r
  rw [mem_gen]
  constructor
  · rintro ⟨x, hx, hdvd⟩
    exact (hZ.mem_iff_of_dvd hdvd).2 (mem_window.1 hx).2
  · intro hr
    have hdvd : (n : ℤ) ∣ r - (a + (r - a) % n) := by
      refine ⟨(r - a) / n, ?_⟩
      have h := Int.emod_add_mul_ediv (r - a) n
      linarith
    refine ⟨a + (r - a) % n, mem_window.2 ⟨?_, (hZ.mem_iff_of_dvd hdvd).1 hr⟩, hdvd⟩
    have h1 := Int.emod_nonneg (r - a) hn'.ne'
    have h2 := Int.emod_lt_of_pos (r - a) hn'
    omega

theorem minZ_window (hn : 0 < n) {a : ℤ} (ha : a ∈ Z) : minZ (window n Z a) = a :=
  minZ_eq (mem_window.2 ⟨by omega, ha⟩) fun _ hx => (mem_window.1 hx).1.1

theorem IsPeriodicSet.diagramAt_diagram (hZ : IsPeriodicSet k n Z) (a : ℤ) :
    IsDiagram k n (diagramAt n Z a) := by
  refine ⟨?_, fun r hr => Finset.mem_Ico.2 (mem_diagramAt.1 hr).1⟩
  unfold diagramAt translate
  rw [Finset.card_image_of_injective _ (add_left_injective (-a))]
  exact (hZ.window_config a).card

/-- Exchanging one element of a configuration exchanges one residue class of its periodic set. -/
theorem gen_insert_erase {X : Finset ℤ} (hX : IsConfig k n X) {p q : ℤ} (hp : p ∈ X) :
    gen n (insert q (X.erase p)) = exchange n (gen n X) p q := by
  ext r
  unfold exchange
  rw [Set.mem_ofPred_eq, mem_gen, mem_gen]
  constructor
  · rintro ⟨x, hx, hdvd⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Or.inr hdvd
    · obtain ⟨hxp, hxX⟩ := Finset.mem_erase.1 hx
      refine Or.inl ⟨⟨x, hxX, hdvd⟩, fun hrp => hxp ?_⟩
      have hd : (n : ℤ) ∣ x - p := by
        have h := dvd_sub hrp hdvd
        rwa [show r - p - (r - x) = x - p by ring] at h
      exact basic_eq_of_dvd hd (hX.span p hp x hxX) (hX.span x hxX p hp)
  · rintro (⟨⟨x, hxX, hdvd⟩, hrp⟩ | hdvd)
    · refine ⟨x, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, hxX⟩), hdvd⟩
      rintro rfl
      exact hrp hdvd
    · exact ⟨q, Finset.mem_insert_self _ _, hdvd⟩

/-! ## The lexicographic order -/

theorem LexLT.irrefl (A : Finset ℤ) : ¬ LexLT A A := by
  rintro ⟨r, h1, h2, _⟩
  exact h2 h1

theorem LexLT.trans {A B C : Finset ℤ} (h1 : LexLT A B) (h2 : LexLT B C) : LexLT A C := by
  obtain ⟨r, hrB, hrA, hr⟩ := h1
  obtain ⟨s, hsC, hsB, hs⟩ := h2
  rcases lt_trichotomy r s with hlt | rfl | hlt
  · exact ⟨s, hsC, fun h => hsB ((hr s hlt).1 h),
      fun t ht => (hr t (hlt.trans ht)).trans (hs t ht)⟩
  · exact absurd hrB hsB
  · exact ⟨r, (hs r hlt).1 hrB, hrA, fun t ht => (hr t ht).trans (hs t (hlt.trans ht))⟩

theorem LexLT.asymm {A B : Finset ℤ} (h : LexLT A B) : ¬ LexLT B A :=
  fun h' => LexLT.irrefl A (h.trans h')

theorem lexLT_trichotomy (A B : Finset ℤ) : LexLT A B ∨ A = B ∨ LexLT B A := by
  classical
  by_cases hAB : A = B
  · exact Or.inr (Or.inl hAB)
  have hne : (symmDiff A B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hAB (symmDiff_eq_bot.1 h)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (symmDiff A B) id hne
  have hagree : ∀ s, m < s → (s ∈ A ↔ s ∈ B) := by
    intro s hs
    by_contra hcon
    have hmem : s ∈ symmDiff A B := by
      rw [Finset.mem_symmDiff]
      tauto
    exact absurd (hmax s hmem) (not_le.2 hs)
  rcases Finset.mem_symmDiff.1 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inr ⟨m, h1, h2, fun s hs => (hagree s hs).symm⟩)
  · exact Or.inl ⟨m, h1, h2, hagree⟩

/-! ## The period and the distinguished minimum -/

/-- The minimal period is positive and is a period. -/
theorem basic_period_mem (hn : 0 < n) (hZ : IsPeriodicSet k n Z) :
    0 < period Z ∧ ∀ r : ℤ, r + period Z ∈ Z ↔ r ∈ Z :=
  Nat.sInf_mem (s := {p : ℕ | 0 < p ∧ ∀ r : ℤ, r + p ∈ Z ↔ r ∈ Z}) ⟨n, hn, hZ.periodic⟩

/-- Every period of `Z` is a multiple of the minimal one. -/
theorem IsPeriodicSet.period_dvd (hn : 0 < n) (hZ : IsPeriodicSet k n Z) {t : ℤ}
    (ht : ∀ r : ℤ, r + t ∈ Z ↔ r ∈ Z) : (period Z : ℤ) ∣ t := by
  obtain ⟨hpos, hper⟩ := basic_period_mem hn hZ
  have hpos' : (0 : ℤ) < period Z := by exact_mod_cast hpos
  have h1 := Int.emod_nonneg t hpos'.ne'
  have h2 := Int.emod_lt_of_pos t hpos'
  by_contra hcon
  have h3 : t % period Z ≠ 0 := fun h => hcon (Int.dvd_of_emod_eq_zero h)
  have hcast : ((t % period Z).toNat : ℤ) = t % period Z := Int.toNat_of_nonneg h1
  have hle : period Z ≤ (t % period Z).toNat := by
    refine Nat.sInf_le ⟨by omega, fun r => ?_⟩
    rw [hcast, ← basic_mem_add_mul hper (r + t % period Z) (t / period Z), add_assoc,
      mul_comm, Int.emod_add_mul_ediv]
    exact ht r
  omega

theorem IsPeriodicSet.period_spec (hn : 0 < n) (hZ : IsPeriodicSet k n Z) :
    0 < period Z ∧ period Z ∣ n ∧ ∀ r : ℤ, r + period Z ∈ Z ↔ r ∈ Z := by
  obtain ⟨hpos, hper⟩ := basic_period_mem hn hZ
  exact ⟨hpos, by exact_mod_cast hZ.period_dvd hn hZ.periodic, hper⟩

/-- A nonempty finite family of finite sets has a lexicographically minimal member. -/
theorem basic_exists_lex_min (f : ℤ → Finset ℤ) (S : Finset ℤ) (hS : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, ¬ LexLT (f b) (f a) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton c =>
    refine ⟨c, Finset.mem_singleton_self c, fun b hb => ?_⟩
    rw [Finset.mem_singleton.1 hb]
    exact LexLT.irrefl _
  | cons c S hc hS ih =>
    obtain ⟨a, ha, hmin⟩ := ih
    by_cases hca : LexLT (f c) (f a)
    · refine ⟨c, Finset.mem_cons_self c S, fun b hb hbc => ?_⟩
      rcases Finset.mem_cons.1 hb with rfl | hb
      · exact LexLT.irrefl _ hbc
      · exact hmin b hb (hbc.trans hca)
    · refine ⟨a, Finset.mem_cons_of_mem ha, fun b hb => ?_⟩
      rcases Finset.mem_cons.1 hb with rfl | hb
      · exact hca
      · exact hmin b hb

/-- Membership in `minLexSet`. -/
theorem basic_mem_minLexSet {a : ℤ} :
    a ∈ minLexSet k n Z ↔ a ∈ minSet k n Z ∧
      ∀ b ∈ minSet k n Z, ¬ LexLT (diagramAt n Z b) (diagramAt n Z a) := by
  classical
  unfold minLexSet
  rw [Finset.mem_filter]

theorem minLexSet_nonempty (hn : 0 < n) (hZ : IsPeriodicSet k n Z) :
    (minLexSet k n Z).Nonempty := by
  obtain ⟨a, ha, hmin⟩ := basic_exists_lex_min (diagramAt n Z) _ (minSet_nonempty hn hZ)
  exact ⟨a, basic_mem_minLexSet.2 ⟨ha, hmin⟩⟩

theorem aStar_mem_minLexSet (hn : 0 < n) (hZ : IsPeriodicSet k n Z) :
    aStar k n Z ∈ minLexSet k n Z :=
  (minLexSet_nonempty hn hZ).csInf_mem

theorem aStar_mem_minSet (hn : 0 < n) (hZ : IsPeriodicSet k n Z) :
    aStar k n Z ∈ minSet k n Z :=
  (basic_mem_minLexSet.1 (aStar_mem_minLexSet hn hZ)).1

/-- The diagram at `a*` is lexicographically at most the diagram at any global minimum. -/
theorem aStar_lex (hn : 0 < n) (hZ : IsPeriodicSet k n Z) {b : ℤ} (hb : b ∈ minSet k n Z) :
    diagramAt n Z (aStar k n Z) = diagramAt n Z b ∨
      LexLT (diagramAt n Z (aStar k n Z)) (diagramAt n Z b) := by
  have hmin := (basic_mem_minLexSet.1 (aStar_mem_minLexSet hn hZ)).2 b hb
  rcases lexLT_trichotomy (diagramAt n Z (aStar k n Z)) (diagramAt n Z b) with h | h | h
  · exact Or.inr h
  · exact Or.inl h
  · exact absurd h hmin

/-- The diagram at `a*` is strictly smaller than the diagram at any earlier representative
`b ∈ minSet k n Z` with `b < aStar k n Z`. -/
theorem aStar_lex_strict (hn : 0 < n) (hZ : IsPeriodicSet k n Z) {b : ℤ}
    (hb : b ∈ minSet k n Z) (hlt : b < aStar k n Z) :
    LexLT (diagramAt n Z (aStar k n Z)) (diagramAt n Z b) := by
  rcases aStar_lex hn hZ hb with h | h
  · have hmem : b ∈ minLexSet k n Z := by
      refine basic_mem_minLexSet.2 ⟨hb, ?_⟩
      rw [← h]
      exact (basic_mem_minLexSet.1 (aStar_mem_minLexSet hn hZ)).2
    have hle : aStar k n Z ≤ b := csInf_le (minLexSet k n Z).bddBelow (Finset.mem_coe.2 hmem)
    exact absurd hle (not_le.2 hlt)
  · exact h

end ResidualGrassmannian
