-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Proofs.Basic
public import ResidualGrassmannian.Proofs.MinLex
public import ResidualGrassmannian.Proofs.BoxClosed
public import ResidualGrassmannian.Proofs.Suffix
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# The extremal-block case

Write `n = g m` and `k = g κ` with `g = gcd(k, n)`. The divisibility hypothesis `k ∣ n` or
`(n - k) ∣ n` says that `κ = 1` or `κ = m - 1`. It is used only through the inequality
`κ (m - κ) < m`, so the two cases are treated together. It implies that between two global minima
at distance `m` a periodic set consists of the first `κ` positions.
-/

@[expose] public section

namespace ResidualGrassmannian

open Finset

variable {k n : ℕ}

/-! ## Global minima on all of `ℤ` -/

/-- The height of `Z` is globally minimal at `c`, where `c` is any integer. -/
def extremalblock_IsMin (k n : ℕ) (Z : Set ℤ) (c : ℤ) : Prop :=
  ∀ s, height k n Z c ≤ height k n Z s

theorem extremalblock_isMin_add {Z : Set ℤ} (hn : 0 < n) (hZ : IsPeriodicSet k n Z) {p : ℕ}
    (hpn : p ∣ n) (hp : ∀ r : ℤ, r + p ∈ Z ↔ r ∈ Z) (c : ℤ) :
    extremalblock_IsMin k n Z (c + p) ↔ extremalblock_IsMin k n Z c := by
  unfold extremalblock_IsMin
  rw [hZ.height_add_period hn hpn hp]

theorem extremalblock_isMin_add_mul {Z : Set ℤ} (hn : 0 < n) (hZ : IsPeriodicSet k n Z) {p : ℕ}
    (hpn : p ∣ n) (hp : ∀ r : ℤ, r + p ∈ Z ↔ r ∈ Z) (c j : ℤ) :
    extremalblock_IsMin k n Z (c + j * p) ↔ extremalblock_IsMin k n Z c := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [← ih, ← extremalblock_isMin_add hn hZ hpn hp (c + i * p)]
    ring_nf
  | pred i ih =>
    rw [← ih, ← extremalblock_isMin_add hn hZ hpn hp (c + (-(i : ℤ) - 1) * p)]
    ring_nf

/-- Comparison of two sets `Z ⊆ G` on `[b, c)`: if `b` is a global minimum for `Z` and `c` is one
for `G`, then both are global minima for both sets, and the sets agree on `[b, c)`. -/
theorem extremalblock_compare {Z G : Set ℤ} {b c : ℤ} (hbc : b ≤ c)
    (hsub : ∀ r, b ≤ r → r < c → r ∈ Z → r ∈ G) (hn : 0 < n)
    (hb : extremalblock_IsMin k n Z b) (hc : extremalblock_IsMin k n G c) :
    extremalblock_IsMin k n G b ∧ extremalblock_IsMin k n Z c ∧
      ∀ r, b ≤ r → r < c → (r ∈ Z ↔ r ∈ G) := by
  have h1 := height_sub k n Z hbc
  have h2 := height_sub k n G hbc
  have h3 := hb c
  have h4 := hc b
  have h5 := count_mono_set hsub
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h6 : (n : ℤ) * count Z b c ≤ n * count G b c := mul_le_mul_of_nonneg_left h5 hn'.le
  have h7 : (n : ℤ) * count Z b c = n * count G b c := by linarith
  refine ⟨fun s => ?_, fun s => ?_, eq_of_count_eq hsub (mul_left_cancel₀ hn'.ne' h7)⟩
  · have := hc s
    linarith
  · have := hb s
    linarith

/-- If two sets agree on `[b, c)`, `b` is a global minimum for both and `c` is one for the first,
then `c` is one for the second. -/
theorem extremalblock_transfer {Z G : Set ℤ} {b c : ℤ} (hbc : b ≤ c)
    (h : ∀ r, b ≤ r → r < c → (r ∈ Z ↔ r ∈ G)) (hb : extremalblock_IsMin k n Z b)
    (hbG : extremalblock_IsMin k n G b) (hc : extremalblock_IsMin k n Z c) :
    extremalblock_IsMin k n G c := by
  intro s
  have h1 := height_sub k n Z hbc
  have h2 := height_sub k n G hbc
  rw [count_congr h] at h1
  have h3 := hb c
  have h4 := hc b
  have h5 := hbG s
  linarith

/-! ## Extremal ratios -/

/-- `n = g m` and `k = g κ` with `κ` and `m` coprime, `0 < κ < m` and `κ (m - κ) < m`. -/
structure extremalblock_Ratio (k n m κ : ℕ) : Prop where
  factor : ∃ g : ℕ, 0 < g ∧ n = g * m ∧ k = g * κ
  coprime : Nat.Coprime m κ
  pos : 0 < κ
  lt : κ < m
  extremal : (κ : ℤ) * (m - κ) < m

theorem extremalblock_ratio (hk : 0 < k) (hkn : k < n) (h : k ∣ n ∨ (n - k) ∣ n) :
    extremalblock_Ratio k n (n / Nat.gcd k n) (k / Nat.gcd k n) := by
  have hg : 0 < Nat.gcd k n := Nat.gcd_pos_of_pos_left n hk
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hgk := Nat.gcd_dvd_left k n
  have hgn := Nat.gcd_dvd_right k n
  have hdk : k ∣ n → k ∣ Nat.gcd k n := fun h => Nat.dvd_gcd dvd_rfl h
  have hdn : (n - k) ∣ n → (n - k) ∣ Nat.gcd k n := fun h => by
    refine Nat.dvd_gcd ?_ h
    have := Nat.dvd_sub h (dvd_refl (n - k))
    rwa [Nat.sub_sub_self hkn.le] at this
  generalize Nat.gcd k n = g at *
  obtain ⟨κ, rfl⟩ := hgk
  obtain ⟨m, rfl⟩ := hgn
  rw [Nat.mul_div_cancel_left _ hg, Nat.mul_div_cancel_left _ hg] at *
  have hκ : 0 < κ := Nat.pos_of_mul_pos_left hk
  have hκm : κ < m := lt_of_mul_lt_mul_left hkn hg.le
  refine ⟨⟨g, hg, rfl, rfl⟩, hcop.symm, hκ, hκm, ?_⟩
  rcases h with h | h
  · have h1 : g * κ ≤ g * 1 := by simpa using Nat.le_of_dvd hg (hdk h)
    have h2 : κ = 1 := le_antisymm (le_of_mul_le_mul_left h1 hg) hκ
    subst h2
    push_cast
    linarith
  · have h1 : g * (m - κ) ≤ g * 1 := by
      rw [Nat.mul_sub]
      simpa using Nat.le_of_dvd hg (hdn h)
    have h2 : m - κ ≤ 1 := le_of_mul_le_mul_left h1 hg
    have h3 : (m : ℤ) = κ + 1 := by omega
    rw [h3]
    linarith

variable {m κ : ℕ}

theorem extremalblock_Ratio.height_sub (h : extremalblock_Ratio k n m κ) (Z : Set ℤ) :
    ∃ g : ℤ, 0 < g ∧ ∀ r s : ℤ, r ≤ s →
      height k n Z s - height k n Z r = g * (m * count Z r s - κ * (s - r)) := by
  obtain ⟨g, hg, hn, hk⟩ := h.factor
  refine ⟨g, by exact_mod_cast hg, fun r s hrs => ?_⟩
  rw [ResidualGrassmannian.height_sub k n Z hrs]
  have hn' : (n : ℤ) = g * m := by exact_mod_cast hn
  have hk' : (k : ℤ) = g * κ := by exact_mod_cast hk
  linear_combination (count Z r s) * hn' - (s - r) * hk'

theorem extremalblock_Ratio.count_le (h : extremalblock_Ratio k n m κ) {Z : Set ℤ} {w c : ℤ}
    (hc : extremalblock_IsMin k n Z c) (hwc : w ≤ c) : (m : ℤ) * count Z w c ≤ κ * (c - w) := by
  obtain ⟨g, hg, hH⟩ := h.height_sub Z
  have h1 := hH w c hwc
  have h2 := hc w
  by_contra hlt
  have : 0 < g * (m * count Z w c - κ * (c - w)) := mul_pos hg (by linarith)
  linarith

theorem extremalblock_Ratio.le_count (h : extremalblock_Ratio k n m κ) {Z : Set ℤ} {w c : ℤ}
    (hw : extremalblock_IsMin k n Z w) (hwc : w ≤ c) : (κ : ℤ) * (c - w) ≤ m * count Z w c := by
  obtain ⟨g, hg, hH⟩ := h.height_sub Z
  have h1 := hH w c hwc
  have h2 := hw c
  by_contra hlt
  have : 0 < g * (κ * (c - w) - m * count Z w c) := mul_pos hg (by linarith)
  linarith

theorem extremalblock_Ratio.isMin_of_count (h : extremalblock_Ratio k n m κ) {Z : Set ℤ} {w c : ℤ}
    (hc : extremalblock_IsMin k n Z c) (hwc : w ≤ c)
    (he : (m : ℤ) * count Z w c = κ * (c - w)) : extremalblock_IsMin k n Z w := by
  obtain ⟨g, hg, hH⟩ := h.height_sub Z
  have h1 := hH w c hwc
  rw [he, sub_self, mul_zero] at h1
  intro s
  have := hc s
  linarith

/-- The last `m - κ` positions before a global minimum are not in `Z`. -/
theorem extremalblock_Ratio.notMem (h : extremalblock_Ratio k n m κ) {Z : Set ℤ} {w c : ℤ}
    (hc : extremalblock_IsMin k n Z c) (hw : c - m + κ ≤ w) (hwc : w < c) : w ∉ Z := by
  intro hwZ
  have h1 := h.count_le hc hwc.le
  have h2 : count Z w c = count Z w (w + 1) + count Z (w + 1) c :=
    count_add Z (by omega) (by omega)
  have h3 : count Z w (w + 1) = 1 := by
    rw [count_succ Z le_rfl, count_self, ite_eq_left hwZ, zero_add]
  have h4 := count_nonneg Z (w + 1) c
  have hm : (0 : ℤ) ≤ m := by positivity
  have h5 : (m : ℤ) * 1 ≤ m * count Z w c := mul_le_mul_of_nonneg_left (by linarith) hm
  have h6 : (κ : ℤ) * (c - w) ≤ κ * (m - κ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h7 := h.extremal
  linarith

theorem extremalblock_count_block {Z : Set ℤ} {c : ℤ} (hκ : κ ≤ m)
    (h : ∀ r, c ≤ r → r < c + m → (r ∈ Z ↔ r < c + κ)) : count Z c (c + m) = κ := by
  classical
  have h1 : (Finset.Ico c (c + m)).filter (· ∈ Z) = Finset.Ico c (c + κ) := by
    ext r
    rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, (h r h1 h2).1 h3⟩
    · rintro ⟨h1, h2⟩
      have h3 : r < c + m := by omega
      exact ⟨⟨h1, h3⟩, (h r h1 h3).2 h2⟩
  have h2 : ((Finset.Ico c (c + (κ : ℤ))).card : ℤ) = κ := by
    rw [Int.card_Ico]
    omega
  unfold count
  rw [← h2, ← h1]

/-- Between two global minima `c` and `c + m`, the set `Z` consists of the first `κ` positions. -/
theorem extremalblock_Ratio.block (h : extremalblock_Ratio k n m κ) {Z : Set ℤ} {c : ℤ}
    (hc : extremalblock_IsMin k n Z c) (hcm : extremalblock_IsMin k n Z (c + m)) :
    ∀ r, c ≤ r → r < c + m → (r ∈ Z ↔ r < c + κ) := by
  have hm : (0 : ℤ) < m := by exact_mod_cast h.pos.trans h.lt
  have h1 := h.count_le hcm (by linarith : c ≤ c + m)
  have h2 := h.le_count hc (by linarith : c ≤ c + m)
  have h3 : count Z c (c + m) = κ := by
    refine mul_left_cancel₀ hm.ne' ?_
    linarith
  have h4 : count {r : ℤ | r < c + κ} c (c + m) = κ :=
    extremalblock_count_block h.lt.le fun r _ _ => Iff.rfl
  refine eq_of_count_eq (Z' := {r : ℤ | r < c + κ}) (fun r _ hr2 hrZ => ?_) (h3.trans h4.symm)
  by_contra hr
  have hr' : ¬ r < c + κ := hr
  exact h.notMem hcm (by linarith) hr2 hrZ

/-- If `a` and `a - m` are global minima and the diagram at the global minimum `c` is
lexicographically larger than the diagram at `a`, then `c - m` is a global minimum. -/
theorem extremalblock_Ratio.isMin_sub (h : extremalblock_Ratio k n m κ) {G : Set ℤ}
    (hG : IsPeriodicSet k n G) (hmn : m ≤ n) {a c : ℤ} (ha : extremalblock_IsMin k n G a)
    (ham : extremalblock_IsMin k n G (a - m)) (hc : extremalblock_IsMin k n G c)
    (hlex : LexLT (diagramAt n G a) (diagramAt n G c)) : extremalblock_IsMin k n G (c - m) := by
  have hκ := h.lt
  have hblock := h.block ham (by simpa using ha)
  have hper : ∀ r : ℤ, r + n ∈ G ↔ r ∈ G := hG.periodic
  obtain ⟨t, htc, hta, hs⟩ := hlex
  rw [mem_diagramAt] at htc hta
  obtain ⟨⟨ht0, htn⟩, htc⟩ := htc
  have hta' : t + a ∉ G := fun hh => hta ⟨⟨ht0, htn⟩, hh⟩
  have htm : t < n - m := by
    by_contra hge
    have h1 : t + a - n ∉ G := by
      rwa [← hper, sub_add_cancel]
    have h2 : t + c - n ∈ G := by
      rwa [← hper, sub_add_cancel]
    rw [hblock _ (by omega) (by omega)] at h1
    exact h.notMem hc (by omega) (by omega) h2
  have hcb : ∀ r, c - m ≤ r → r < c - m + m → (r ∈ G ↔ r < c - m + κ) := by
    intro r hr1 hr2
    have h1 := hs (r - c + n) (by omega)
    rw [mem_diagramAt, mem_diagramAt] at h1
    have h2 : (0 ≤ r - c + n ∧ r - c + n < n) := by omega
    simp only [h2, true_and, and_self] at h1
    rw [show r - c + n + a = (r - c + a) + n by ring, show r - c + n + c = r + n by ring, hper,
      hper, hblock _ (by omega) (by omega)] at h1
    rw [← h1]
    omega
  have hcount := extremalblock_count_block h.lt.le hcb
  rw [sub_add_cancel] at hcount
  refine h.isMin_of_count hc (by omega) ?_
  rw [hcount]
  ring

/-! ## The extremal-block hypothesis -/

/-- Auxiliary extremal-block data for an `IsPeriodicSet k n Z` with minimal period `p`: the `minima`
field characterizes global minima `c ∈ [0, p)` as `{j * m | j < r} ∩ [0, p)` (quantifying only over
`c ∈ [0, p)` without requiring `(r - 1) * m < p`; the public `ExtremalBlock` definition enforces
exact finset equality). -/
structure extremalblock_Data (k n m κ p r : ℕ) (Z : Set ℤ) : Prop where
  ratio : extremalblock_Ratio k n m κ
  n_pos : 0 < n
  periodicSet : IsPeriodicSet k n Z
  p_pos : 0 < p
  p_dvd : p ∣ n
  period : ∀ s : ℤ, s + p ∈ Z ↔ s ∈ Z
  minimal : ∀ t : ℤ, (∀ s : ℤ, s + t ∈ Z ↔ s ∈ Z) → (p : ℤ) ∣ t
  r_pos : 0 < r
  minima : ∀ c : ℤ, 0 ≤ c → c < p →
    (extremalblock_IsMin k n Z c ↔ ∃ j : ℕ, j < r ∧ (j : ℤ) * m = c)

theorem extremalblock_data (hk : 0 < k) (hkn : k < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z)
    (hb : ExtremalBlock k n Z) :
    ∃ m κ r : ℕ, extremalblock_Data k n m κ (period Z) r Z := by
  have hn : 0 < n := by omega
  obtain ⟨hdvd, r, hr, hmin⟩ := hb
  obtain ⟨hp0, hpn, hp⟩ := hZ.period_spec hn
  refine ⟨n / Nat.gcd k n, k / Nat.gcd k n, r, extremalblock_ratio hk hkn hdvd, hn, hZ, hp0, hpn,
    hp, fun t ht => hZ.period_dvd hn ht, hr, fun c hc0 hcp => ?_⟩
  have hpn' : (period Z : ℤ) ≤ n := by exact_mod_cast Nat.le_of_dvd hn hpn
  have h1 := Finset.ext_iff.1 hmin c
  rw [Finset.mem_filter, mem_minSet, Finset.mem_image] at h1
  constructor
  · intro hc
    obtain ⟨j, hj, hjc⟩ := h1.1 ⟨⟨⟨hc0, by omega⟩, hc⟩, hcp⟩
    exact ⟨j, Finset.mem_range.1 hj, hjc⟩
  · rintro ⟨j, hj, hjc⟩
    exact (h1.2 ⟨j, Finset.mem_range.2 hj, hjc⟩).1.2

variable {p r : ℕ} {Z G : Set ℤ}

theorem extremalblock_Data.isMin_mul (h : extremalblock_Data k n m κ p r Z) (j : ℤ) :
    extremalblock_IsMin k n Z (j * p) := by
  have h0 : extremalblock_IsMin k n Z 0 :=
    (h.minima 0 le_rfl (by exact_mod_cast h.p_pos)).2 ⟨0, h.r_pos, by simp⟩
  have := (extremalblock_isMin_add_mul h.n_pos h.periodicSet h.p_dvd h.period 0 j).2 h0
  rwa [zero_add] at this

theorem extremalblock_Data.isMin_base (h : extremalblock_Data k n m κ p r Z) :
    extremalblock_IsMin k n Z ((n : ℤ) - p) := by
  obtain ⟨d, hd⟩ := h.p_dvd
  have := h.isMin_mul ((d : ℤ) - 1)
  rwa [show ((d : ℤ) - 1) * p = (n : ℤ) - p by rw [hd]; push_cast; ring] at this

theorem extremalblock_Data.isMin_base_add (h : extremalblock_Data k n m κ p r Z) (c : ℤ) :
    extremalblock_IsMin k n Z ((n : ℤ) - p + c) ↔ extremalblock_IsMin k n Z c := by
  obtain ⟨d, hd⟩ := h.p_dvd
  have := extremalblock_isMin_add_mul h.n_pos h.periodicSet h.p_dvd h.period c ((d : ℤ) - 1)
  rwa [show c + ((d : ℤ) - 1) * p = (n : ℤ) - p + c by rw [hd]; push_cast; ring] at this

theorem extremalblock_Data.m_dvd_n (h : extremalblock_Data k n m κ p r Z) : (m : ℤ) ∣ n := by
  obtain ⟨g, _, hg, _⟩ := h.ratio.factor
  exact ⟨g, by rw [hg]; push_cast; ring⟩

theorem extremalblock_Data.m_dvd_p (h : extremalblock_Data k n m κ p r Z) : (m : ℤ) ∣ p := by
  have hp : (0 : ℤ) ≤ p := by positivity
  have h0 : extremalblock_IsMin k n Z 0 := by simpa using h.isMin_mul 0
  have h1 : extremalblock_IsMin k n Z p := by simpa using h.isMin_mul 1
  have h2 := h.ratio.count_le h1 hp
  have h3 := h.ratio.le_count h0 hp
  have h4 : (κ : ℤ) * p = m * count Z 0 p := by linarith
  have hcop : IsCoprime (m : ℤ) (κ : ℤ) := Nat.isCoprime_iff_coprime.2 h.ratio.coprime
  exact hcop.dvd_of_dvd_mul_left ⟨_, h4⟩

theorem extremalblock_Data.m_pos (h : extremalblock_Data k n m κ p r Z) : (0 : ℤ) < m := by
  exact_mod_cast h.ratio.pos.trans h.ratio.lt

/-- If all multiples of `m` are global minima, then `m` is a period. -/
theorem extremalblock_Data.period_of_isMin (h : extremalblock_Data k n m κ p r Z)
    (hall : ∀ j : ℤ, extremalblock_IsMin k n Z (j * m)) : ∀ s : ℤ, s + m ∈ Z ↔ s ∈ Z := by
  have hm := h.m_pos
  have hb : ∀ j s : ℤ, j * m ≤ s → s < j * m + m → (s ∈ Z ↔ s < j * m + κ) := fun j =>
    h.ratio.block (hall j) (by simpa [add_mul] using hall (j + 1))
  intro s
  have h1 := Int.emod_add_mul_ediv s m
  have h2 := Int.emod_nonneg s hm.ne'
  have h3 := Int.emod_lt_of_pos s hm
  have h4 : (m : ℤ) * (s / m) = s / m * m := mul_comm _ _
  have h5 : (s / m + 1) * m = s / m * m + m := by ring
  rw [hb (s / m) s (by linarith) (by linarith), hb (s / m + 1) (s + m) (by linarith) (by linarith),
    h5]
  constructor <;> intro h6 <;> linarith

/-- If `m < p`, the last multiple of `m` before `n` is not a global minimum. -/
theorem extremalblock_Data.not_isMin_last (h : extremalblock_Data k n m κ p r Z) (hmp : m < p) :
    ¬ extremalblock_IsMin k n Z ((n : ℤ) - m) := by
  intro hlast
  have hm := h.m_pos
  have hmp' : (m : ℤ) < p := by exact_mod_cast hmp
  rw [show (n : ℤ) - m = n - p + (p - m) by ring, h.isMin_base_add,
    h.minima _ (by linarith) (by linarith)] at hlast
  obtain ⟨i, hir, hi⟩ := hlast
  have hp : (p : ℤ) = (i + 1) * m := by linarith
  have hall : ∀ j : ℤ, extremalblock_IsMin k n Z (j * m) := by
    intro j
    have hi0 : (0 : ℤ) < i + 1 := by positivity
    have h1 := Int.emod_add_mul_ediv j (i + 1)
    have h2 := Int.emod_nonneg j hi0.ne'
    have h3 := Int.emod_lt_of_pos j hi0
    have h4 : extremalblock_IsMin k n Z (j % (i + 1) * m) := by
      refine (h.minima _ (mul_nonneg h2 hm.le) ?_).2 ⟨(j % (i + 1)).toNat, by omega, ?_⟩
      · rw [hp]
        exact mul_lt_mul_of_pos_right h3 hm
      · rw [Int.toNat_of_nonneg h2]
    rw [← extremalblock_isMin_add_mul h.n_pos h.periodicSet h.p_dvd h.period _ (j / (i + 1))] at h4
    have h5 : j % (i + 1) * m + j / (i + 1) * p = j * m := by
      rw [hp]
      linear_combination (m : ℤ) * h1
    rwa [h5] at h4
  have h1 := Int.le_of_dvd hm (h.minimal m (h.period_of_isMin hall))
  linarith

/-- Step 1: a periodic set which contains `Z` on `[n - p, n)` has `a* ≤ n - p`. -/
theorem extremalblock_Data.aStar_le (h : extremalblock_Data k n m κ p r Z)
    (hG : IsPeriodicSet k n G)
    (hsub : ∀ s ∈ Z, (n : ℤ) - p ≤ s → s < n → s ∈ G) : aStar k n G ≤ n - p := by
  have hn := h.n_pos
  have hm := h.m_pos
  by_contra hlt
  rw [not_le] at hlt
  have haset := aStar_mem_minSet hn hG
  have hlex : ∀ c, 0 ≤ c → c < aStar k n G → extremalblock_IsMin k n G c →
      LexLT (diagramAt n G (aStar k n G)) (diagramAt n G c) := by
    intro c hc0 hca hc
    exact aStar_lex_strict hn hG (mem_minSet.2 ⟨⟨hc0, hca.trans (mem_minSet.1 haset).1.2⟩, hc⟩) hca
  obtain ⟨⟨ha0, han⟩, hamin⟩ := mem_minSet.1 haset
  generalize aStar k n G = a at *
  have hamin' : extremalblock_IsMin k n G a := hamin
  obtain ⟨hbG, haZ, hagree⟩ := extremalblock_compare hlt.le
    (fun s hs1 hs2 hs => hsub s hs hs1 (hs2.trans han)) hn h.isMin_base hamin'
  have haZ' : extremalblock_IsMin k n Z (a - (n - p)) := by
    rw [← h.isMin_base_add]
    simpa using haZ
  obtain ⟨i, hir, hi⟩ := (h.minima _ (by linarith) (by linarith)).1 haZ'
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      simp at hi
      linarith
    · exact h0
  have him : (m : ℤ) ≤ i * m := by
    have : (1 : ℤ) ≤ i := by exact_mod_cast hi0
    nlinarith
  have hmp : m < p := by
    have : (m : ℤ) < p := by linarith
    exact_mod_cast this
  have hpn : (p : ℤ) ≤ n := by exact_mod_cast Nat.le_of_dvd hn h.p_dvd
  have hamZ : extremalblock_IsMin k n Z (a - m) := by
    have h1 := (h.minima (a - (n - p) - m) (by linarith) (by linarith)).2
      ⟨i - 1, by omega, by rw [Nat.cast_sub hi0]; push_cast; linarith⟩
    rw [← h.isMin_base_add] at h1
    rwa [show (n : ℤ) - p + (a - (n - p) - m) = a - m by ring] at h1
  have hamG : extremalblock_IsMin k n G (a - m) :=
    extremalblock_transfer (by linarith) (fun s hs1 hs2 => hagree s hs1 (by linarith))
      h.isMin_base hbG hamZ
  have hmn : m ≤ n := by omega
  have hdesc : ∀ j : ℕ, 0 ≤ a - j * m → extremalblock_IsMin k n G (a - j * m - m) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using hamG
    | succ j ih =>
      intro hj
      push_cast at hj ⊢
      have h1 := ih (by linarith)
      rw [show a - (j : ℤ) * m - m = a - (j + 1) * m by ring] at h1
      refine h.ratio.isMin_sub hG hmn hamin' hamG h1 (hlex _ hj ?_ h1)
      have : (0 : ℤ) < (j + 1) * m := by positivity
      linarith
  have hadvd : (m : ℤ) ∣ a := by
    have h1 : a = n - p + i * m := by linarith
    rw [h1]
    exact dvd_add (dvd_sub h.m_dvd_n h.m_dvd_p) (dvd_mul_left _ _)
  obtain ⟨d, hd⟩ := hadvd
  have hd0 : 0 ≤ d := by
    by_contra hneg
    have : (m : ℤ) * d < 0 := mul_neg_of_pos_of_neg hm (by linarith)
    linarith
  have hlast := hdesc d.toNat (by rw [Int.toNat_of_nonneg hd0, hd, mul_comm, sub_self])
  rw [Int.toNat_of_nonneg hd0, hd, mul_comm, sub_self, zero_sub,
    ← extremalblock_isMin_add hn hG dvd_rfl hG.periodic, neg_add_eq_sub] at hlast
  have hmp' : (m : ℤ) < p := by exact_mod_cast hmp
  obtain ⟨_, hZlast, _⟩ := extremalblock_compare (by linarith : (n : ℤ) - p ≤ n - m)
    (fun s hs1 hs2 hs => hsub s hs hs1 (by linarith)) hn h.isMin_base hlast
  exact h.not_isMin_last hmp hZlast

/-- Two sets with a common period `p > 0` which agree on an interval of length `p` are equal. -/
theorem extremalblock_eq_of_agree (hp0 : 0 < p) (hZ : ∀ s : ℤ, s + p ∈ Z ↔ s ∈ Z)
    (hG : ∀ s : ℤ, s + p ∈ G ↔ s ∈ G) {b : ℤ}
    (h : ∀ s, b ≤ s → s < b + p → (s ∈ Z ↔ s ∈ G)) : G = Z := by
  have hp : (0 : ℤ) < p := by exact_mod_cast hp0
  have hmul : ∀ {A : Set ℤ}, (∀ s : ℤ, s + p ∈ A ↔ s ∈ A) → ∀ s j : ℤ, s + j * p ∈ A ↔ s ∈ A := by
    intro A hA s j
    induction j using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [← ih, ← hA (s + i * p)]
      ring_nf
    | pred i ih =>
      rw [← ih, ← hA (s + (-(i : ℤ) - 1) * p)]
      ring_nf
  ext s
  have h1 := Int.emod_add_mul_ediv (s - b) p
  have h2 := Int.emod_nonneg (s - b) hp.ne'
  have h3 := Int.emod_lt_of_pos (s - b) hp
  have h4 : s = b + (s - b) % p + (s - b) / p * p := by linear_combination -h1
  rw [h4, hmul hG, hmul hZ]
  exact (h _ (by linarith) (by linarith)).symm

/-- Step 3: a periodic set of period at most `p` which contains `Z` on `[n - p, n)` is `Z`. -/
theorem extremalblock_Data.eq_of_period_le (h : extremalblock_Data k n m κ p r Z)
    (hG : IsPeriodicSet k n G)
    (hsub : ∀ s ∈ Z, (n : ℤ) - p ≤ s → s < n → s ∈ G) (hq : ResidualGrassmannian.period G ≤ p) :
    G = Z := by
  have hn := h.n_pos
  have hm := h.m_pos
  obtain ⟨hq0, hqn, hqper⟩ := hG.period_spec hn
  generalize ResidualGrassmannian.period G = q at *
  have hq0' : (0 : ℤ) < q := by exact_mod_cast hq0
  have hqp : (q : ℤ) ≤ p := by exact_mod_cast hq
  -- `n - p` and `n - p + q` are global minima for `G`
  have hbG : extremalblock_IsMin k n G ((n : ℤ) - p) := by
    have ha : extremalblock_IsMin k n G (aStar k n G) := (mem_minSet.1 (aStar_mem_minSet hn hG)).2
    generalize aStar k n G = a at *
    have h1 := Int.emod_add_mul_ediv (a - (n - p)) q
    have h2 := Int.emod_nonneg (a - (n - p)) hq0'.ne'
    have h3 := Int.emod_lt_of_pos (a - (n - p)) hq0'
    rw [show a = (n - p + (a - (n - p)) % q) + (a - (n - p)) / q * q by linear_combination -h1,
      extremalblock_isMin_add_mul hn hG hqn hqper] at ha
    exact (extremalblock_compare (by linarith)
      (fun s hs1 hs2 hs => hsub s hs hs1 (by linarith)) hn h.isMin_base ha).1
  have hbqG := (extremalblock_isMin_add hn hG hqn hqper _).2 hbG
  obtain ⟨_, hbqZ, hagree⟩ := extremalblock_compare (by linarith)
    (fun s hs1 hs2 hs => hsub s hs hs1 (by linarith)) hn h.isMin_base hbqG
  rcases hq.eq_or_lt with rfl | hlt
  · exact extremalblock_eq_of_agree hq0 h.period hqper hagree
  -- if `q < p`, all multiples of `m` are global minima for `G`
  exfalso
  have hlt' : (q : ℤ) < p := by exact_mod_cast hlt
  rw [h.isMin_base_add, h.minima _ hq0'.le hlt'] at hbqZ
  obtain ⟨i, hir, hi⟩ := hbqZ
  have hi0 : (0 : ℤ) < i := by
    by_contra hneg
    have : (i : ℤ) * m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hm.le
    linarith
  have hmq : (m : ℤ) ≤ q := by nlinarith
  have hall : ∀ j : ℤ, extremalblock_IsMin k n G ((n : ℤ) - p + j * m) := by
    intro j
    have h1 := Int.emod_add_mul_ediv j i
    have h2 := Int.emod_nonneg j hi0.ne'
    have h3 := Int.emod_lt_of_pos j hi0
    have h4 : j % i * m < q := by
      rw [← hi]
      exact mul_lt_mul_of_pos_right h3 hm
    have h5 : 0 ≤ j % i * m := mul_nonneg h2 hm.le
    have h6 : extremalblock_IsMin k n Z ((n : ℤ) - p + j % i * m) := by
      rw [h.isMin_base_add]
      exact (h.minima _ h5 (by linarith)).2
        ⟨(j % i).toNat, by omega, by rw [Int.toNat_of_nonneg h2]⟩
    have h7 : extremalblock_IsMin k n G ((n : ℤ) - p + j % i * m) :=
      extremalblock_transfer (by linarith) (fun s hs1 hs2 => hagree s hs1 (by linarith))
        h.isMin_base hbG h6
    rw [← extremalblock_isMin_add_mul hn hG hqn hqper _ (j / i)] at h7
    rwa [show (n : ℤ) - p + j % i * m + j / i * q = n - p + j * m by
      rw [← hi]
      linear_combination (m : ℤ) * h1] at h7
  obtain ⟨d, hd⟩ := h.m_dvd_p
  have hlast := hall (d - 1)
  rw [show (n : ℤ) - p + (d - 1) * m = n - m by rw [hd]; ring] at hlast
  obtain ⟨_, hZlast, _⟩ := extremalblock_compare (by linarith : (n : ℤ) - p ≤ n - m)
    (fun s hs1 hs2 hs => hsub s hs hs1 (by linarith)) hn h.isMin_base hlast
  refine h.not_isMin_last ?_ hZlast
  have : (m : ℤ) < p := by linarith
  exact_mod_cast this

/-- Step 2: every vertex reachable from `H₀` lies in the box and contains `Z₀` on `[n - p, n)`. -/
theorem extremalblock_reaches (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀)
    (hb : ExtremalBlock k n Z₀) {X : Finset ℤ} (hX : Reaches k n (startVertex n Z₀) X) :
    InBox k n X ∧ ∀ s ∈ Z₀, (n : ℤ) - period Z₀ ≤ s → s < n → s ∈ X := by
  have hn : 0 < n := by omega
  obtain ⟨m, κ, r, h⟩ := extremalblock_data hk hkn hZ.periodicSet hb
  induction hX with
  | refl =>
    obtain ⟨hbox, _, _, hp, _⟩ := startVertex_head_proof hk hkn hZ
    refine ⟨hbox, fun s hs hs1 hs2 => ?_⟩
    unfold startVertex
    exact mem_window.2 ⟨⟨by linarith, by linarith⟩, hs⟩
  | @tail X Y _ hXY ih =>
    obtain ⟨hbox, hsub⟩ := ih
    refine ⟨thm_2_3_1_proof hk hkn hbox hXY, fun s hs hs1 hs2 => ?_⟩
    rcases hXY with ⟨htail, z, _, _, _, rfl⟩ | ⟨hhead, v, _, _, _, rfl⟩
    · have h1 : aStar k n (gen n X) ≤ n - period Z₀ :=
        h.aStar_le (hbox.config.gen_periodic hn) fun t ht ht1 ht2 => subset_gen (hsub t ht ht1 ht2)
      have h2 : minZ X < aStar k n (gen n X) := htail
      exact Finset.mem_insert_of_mem
        (Finset.mem_erase.2 ⟨by intro he; linarith, hsub s hs hs1 hs2⟩)
    · have h1 := ((window_property_proof hk hkn hbox).2 hhead).2
      exact Finset.mem_insert_of_mem
        (Finset.mem_erase.2 ⟨by intro he; linarith, hsub s hs hs1 hs2⟩)

/-- Proposition 4.3 = Theorem 1.2(2)(b)(ii): the conclusions of Proposition 4.2 hold under the
extremal-block hypothesis. -/
theorem prop_4_3_proof (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀)
    (hb : ExtremalBlock k n Z₀) {X : Finset ℤ}
    (hX : Reaches k n (startVertex n Z₀) X) :
    minZ X ≤ n - period Z₀ ∧ aStar k n (gen n X) ≤ n - period Z₀ ∧
      (∀ r ∈ Z₀, (n : ℤ) - period Z₀ ≤ r → r < n → r ∈ X) ∧
      (gen n X ≠ Z₀ → period Z₀ < period (gen n X)) := by
  have hn : 0 < n := by omega
  obtain ⟨hbox, hsub⟩ := extremalblock_reaches hk hkn hZ hb hX
  obtain ⟨m, κ, r, h⟩ := extremalblock_data hk hkn hZ.periodicSet hb
  have hG := hbox.config.gen_periodic hn
  have hsubG : ∀ s ∈ Z₀, (n : ℤ) - period Z₀ ≤ s → s < n → s ∈ gen n X :=
    fun s hs hs1 hs2 => subset_gen (hsub s hs hs1 hs2)
  have hp0 : (0 : ℤ) < period Z₀ := by exact_mod_cast h.p_pos
  have hpn : (period Z₀ : ℤ) ≤ n := by exact_mod_cast Nat.le_of_dvd hn h.p_dvd
  refine ⟨minZ_le (hsub _ ?_ le_rfl (by linarith)), h.aStar_le hG hsubG, hsub, fun hne => ?_⟩
  · exact mem_of_mem_minSet hk
      (mem_minSet.2 ⟨⟨by linarith, by linarith⟩, h.isMin_base⟩)
  · by_contra hle
    exact hne (h.eq_of_period_le hG hsubG (not_lt.1 hle))

end ResidualGrassmannian
