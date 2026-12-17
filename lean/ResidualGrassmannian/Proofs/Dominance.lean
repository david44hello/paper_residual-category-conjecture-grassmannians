-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Proofs.Basic
public import ResidualGrassmannian.Proofs.MinLex
public import ResidualGrassmannian.Proofs.BoxClosed
public import ResidualGrassmannian.Proofs.Lyapunov
public import ResidualGrassmannian.Proofs.Suffix
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Lexicographic dominance of the starting diagram

Let `B` be a BASE vertex with `a*(Z_B) = 0` reachable from `H₀ = W(Z₀, p)`. The last edge of a path
from `H₀` to `B` is a HEAD edge `H → B` which replaces `n` by `0`. The Lyapunov triple does not
decrease from `H₀` to `H`, so either `B` is larger than `W(Z₀, 0)` on `[p, n - 1]`, or the two sets
agree there. In the second case `p` is a global minimum of the height of `Z_B`, and the minimality
of the diagram at `0` settles the comparison on `[0, p - 1]`.
-/

@[expose] public section

namespace ResidualGrassmannian

open Finset

variable {k n : ℕ}

/-- The invariant box is closed under directed paths. -/
theorem dominance_inBox_of_reaches (hk : 0 < k) (hkn : k < n) {X Y : Finset ℤ}
    (hX : InBox k n X) (hXY : Reaches k n X Y) : InBox k n Y := by
  induction hXY with
  | refl => exact hX
  | tail _ hE ih => exact thm_2_3_1_proof hk hkn ih hE

/-- Cut a path that starts at a HEAD vertex `X` at its last HEAD vertex `H` before the end: the
Lyapunov triple of `H` is at least that of `X`, and the rest of the path is empty or a HEAD edge
followed by TAIL edges. -/
theorem dominance_last_head (hk : 0 < k) (hkn : k < n) {X Y : Finset ℤ} (hX : InBox k n X)
    (hXh : IsHead k n X) (hXY : Reaches k n X Y) :
    ∃ H, InBox k n H ∧ IsHead k n H ∧ lyapunov k n X ≤ lyapunov k n H ∧
      (H = Y ∨ ∃ T, HeadEdge k n H T ∧ Relation.ReflTransGen (TailEdge k n) T Y) := by
  induction hXY with
  | refl => exact ⟨X, hX, hXh, le_refl _, Or.inl rfl⟩
  | @tail Y W hY hE ih =>
    obtain ⟨H, hHbox, hHh, hle, hcase⟩ := ih
    have hYbox : InBox k n Y := dominance_inBox_of_reaches hk hkn hX hY
    rcases hE with hE | hE
    · rcases hcase with rfl | ⟨T, hHT, hTY⟩
      · exact absurd hE.1 (not_lt.mpr (le_of_lt hHh))
      · exact ⟨H, hHbox, hHh, hle, Or.inr ⟨T, hHT, hTY.tail hE⟩⟩
    · refine ⟨Y, hYbox, hE.1, ?_, Or.inr ⟨W, hE, Relation.ReflTransGen.refl⟩⟩
      rcases hcase with rfl | ⟨T, hHT, hTY⟩
      · exact hle
      · refine hle.trans (le_of_lt ?_)
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hTY with rfl | hTY
        · exact thm_2_3_3_edge_proof hk hkn hHbox hHT hE.1
        · exact thm_2_3_3_path_proof hk hkn hHbox hHT hTY hE.1

/-- The Lyapunov triple does not decrease along a path between two HEAD vertices. -/
theorem dominance_lyapunov_le (hk : 0 < k) (hkn : k < n) {X Y : Finset ℤ} (hX : InBox k n X)
    (hXh : IsHead k n X) (hYh : IsHead k n Y) (hXY : Reaches k n X Y) :
    lyapunov k n X ≤ lyapunov k n Y := by
  obtain ⟨H, hHbox, _, hle, hcase⟩ := dominance_last_head hk hkn hX hXh hXY
  rcases hcase with rfl | ⟨T, hHT, hTY⟩
  · exact hle
  · refine hle.trans (le_of_lt ?_)
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hTY with rfl | hTY
    · exact thm_2_3_3_edge_proof hk hkn hHbox hHT hYh
    · exact thm_2_3_3_path_proof hk hkn hHbox hHT hTY hYh

/-- The order of reversed words on `[0, n - 1]` in terms of sets: the two sets agree on
`[0, n - 1]`, or the largest difference there belongs to the larger one. -/
theorem dominance_of_revWord_le {X Y : Finset ℤ}
    (h : toLex (revWord n 0 X) ≤ toLex (revWord n 0 Y)) :
    (∀ r : ℤ, 0 ≤ r → r < n → (r ∈ X ↔ r ∈ Y)) ∨
      ∃ r : ℤ, 0 ≤ r ∧ r < n ∧ r ∈ Y ∧ r ∉ X ∧ ∀ s, r < s → s < n → (s ∈ X ↔ s ∈ Y) := by
  have hword : ∀ (W : Finset ℤ) (j : Fin n) (r : ℤ), r = (n : ℤ) - 1 - (j : ℕ) →
      revWord n 0 W j = if r ∈ W then 1 else 0 := by
    intro W j r hr
    unfold revWord
    rw [hr, zero_add]
  have hiff : ∀ (j : Fin n) (r : ℤ), r = (n : ℤ) - 1 - (j : ℕ) →
      revWord n 0 X j = revWord n 0 Y j → (r ∈ X ↔ r ∈ Y) := by
    intro j r hr hj
    rw [hword X j r hr, hword Y j r hr] at hj
    by_cases h1 : r ∈ X <;> by_cases h2 : r ∈ Y <;> simp_all
  rcases h.eq_or_lt with heq | hlt
  · left
    intro r hr0 hrn
    have heq' : revWord n 0 X = revWord n 0 Y := heq
    refine hiff ⟨(n - 1 - r).toNat, by omega⟩ r ?_ (congrFun heq' _)
    simp only
    omega
  · right
    obtain ⟨i, hi, hlt⟩ := hlt
    have hilt := i.isLt
    refine ⟨(n : ℤ) - 1 - (i : ℕ), by omega, by omega, ?_, ?_, ?_⟩
    · by_contra hY
      have h2 := hword Y i _ rfl
      rw [ite_eq_right hY] at h2
      have hlt' : revWord n 0 X i < revWord n 0 Y i := hlt
      omega
    · intro hX
      have h1 := hword X i _ rfl
      rw [ite_eq_left hX] at h1
      have h2 := hword Y i _ rfl
      have hlt' : revWord n 0 X i < revWord n 0 Y i := hlt
      split_ifs at h2 <;> omega
    · intro s hs hsn
      have hj : (n - 1 - s).toNat < n := by omega
      refine hiff ⟨(n - 1 - s).toNat, hj⟩ s ?_ (hi ⟨(n - 1 - s).toNat, hj⟩ ?_)
      · simp only
        omega
      · refine Fin.lt_def.mpr ?_
        simp only
        omega

/-- The last edge of a path from a HEAD vertex to a BASE vertex `B` with `a*(Z_B) = 0` is a HEAD
edge `H → B` which replaces `n` by `0`. -/
theorem dominance_last_edge (hk : 0 < k) (hkn : k < n) {H B : Finset ℤ} (hH : InBox k n H)
    (hE : Edge k n H B) (hbase : IsBase k n B) (h0 : aStar k n (gen n B) = 0) :
    IsHead k n H ∧ (n : ℤ) ∈ H ∧ (∀ x ∈ H, 0 < x ∧ x ≤ n) ∧ B = insert 0 (H.erase (n : ℤ)) := by
  have hn : 0 < n := hk.trans hkn
  have hHne : H.Nonempty := hH.config.nonempty hk
  have hBbox : InBox k n B := thm_2_3_1_proof hk hkn hH hE
  have hBmin : minZ B = 0 := hbase.trans h0
  have h0B : (0 : ℤ) ∈ B := hBmin ▸ minZ_mem (hBbox.config.nonempty hk)
  have hmin0 : 0 ≤ minZ H := hH.nonneg
  rcases hE with ⟨_, z, hz1, _, _, hBeq⟩ | ⟨hHh, v, hv1, hv2, _, hBeq⟩
  · exfalso
    rw [hBeq, mem_insert, mem_erase] at h0B
    rcases h0B with h | ⟨hne, hmem⟩
    · omega
    · have := minZ_le hmem
      omega
  · have hper := hH.config.gen_periodic hn
    have hstar := (mem_minSet.mp (aStar_mem_minSet hn hper)).1.1
    have hwin := (window_property_proof hk hkn hH).2 hHh
    have hHh' : aStar k n (gen n H) < minZ H := hHh
    have hv : v = 0 := by
      rw [hBeq, mem_insert, mem_erase] at h0B
      rcases h0B with h | ⟨_, hmem⟩
      · exact h.symm
      · have := minZ_le hmem
        omega
    have hmax : maxZ H = n := by omega
    refine ⟨hHh, hmax ▸ maxZ_mem hHne, fun x hx => ?_, ?_⟩
    · have h1 := minZ_le hx
      have h2 := le_maxZ hx
      omega
    · rw [hBeq, hv, hmax]

/-- Replacing `n` by `0` does not change the periodic set. -/
theorem dominance_gen_eq (hn : 0 < n) {H : Finset ℤ} (hH : IsConfig k n H) (hmem : (n : ℤ) ∈ H) :
    gen n (insert 0 (H.erase (n : ℤ))) = gen n H := by
  have hper := hH.gen_periodic hn
  rw [gen_insert_erase hH hmem]
  ext r
  constructor
  · rintro (⟨hr, _⟩ | hr)
    · exact hr
    · refine (hper.mem_iff_of_dvd (s := (n : ℤ)) ?_).mpr (subset_gen hmem)
      have : r - n = (r - 0) - n := by ring
      rw [this]
      exact Int.dvd_sub hr (Int.dvd_refl _)
  · intro hr
    by_cases hd : (n : ℤ) ∣ r - n
    · right
      have : r - 0 = (r - n) + n := by ring
      rw [this]
      exact Int.dvd_add hd (Int.dvd_refl _)
    · exact Or.inl ⟨hr, hd⟩

/-- If `B ⊆ [0, n - 1]` and `Z₀` agree on `[p, n - 1]`, where `p ≤ n - p` is a period of `Z₀`, and
`0` is the distinguished minimum of `Z_B`, then `B` is at least the window of `Z₀` at `0`. -/
theorem dominance_of_agree (hn : 0 < n) {Z₀ : Set ℤ} (hZ : IsPeriodicSet k n Z₀) {p : ℕ}
    (hp0 : 0 < p) (hpn : p ∣ n) (hp : ∀ r : ℤ, r + p ∈ Z₀ ↔ r ∈ Z₀) (hpp : (p : ℤ) ≤ n - p)
    {B : Finset ℤ} (hBc : IsConfig k n B) (hBgen : ∀ r : ℤ, 0 ≤ r → r < n → (r ∈ B ↔ r ∈ gen n B))
    (hBsub : ∀ r ∈ B, 0 ≤ r ∧ r < n) (h0 : aStar k n (gen n B) = 0)
    (hagree : ∀ r : ℤ, p ≤ r → r < n → (r ∈ B ↔ r ∈ Z₀)) :
    B = window n Z₀ 0 ∨ LexLT (window n Z₀ 0) B := by
  have hper := hBc.gen_periodic hn
  have hp0' : (0 : ℤ) < p := by exact_mod_cast hp0
  have hpn' : (p : ℤ) < n := by omega
  -- the counts on `[0, p)` agree
  have hc1 : count (gen n B) p n = count Z₀ p n :=
    count_congr fun r hr1 hr2 => (hBgen r (by omega) hr2).symm.trans (hagree r hr1 hr2)
  have hc2 := count_add (gen n B) (a := 0) (b := p) (c := n) hp0'.le hpn'.le
  have hc3 := count_add Z₀ (a := 0) (b := p) (c := n) hp0'.le hpn'.le
  have hc4 := hper.card
  have hc5 := hZ.card
  have hc : count (gen n B) 0 p = count Z₀ 0 p := by omega
  -- hence `p` is a global minimum
  have hh1 := height_sub k n (gen n B) (r := 0) (s := p) hp0'.le
  have hh2 := height_sub k n Z₀ (r := 0) (s := p) hp0'.le
  have hh3 := hZ.height_add_period hn hpn hp 0
  rw [zero_add] at hh3
  rw [hc] at hh1
  have hh4 : height k n (gen n B) p = height k n (gen n B) 0 := by linarith
  have h0min : (0 : ℤ) ∈ minSet k n (gen n B) := h0 ▸ aStar_mem_minSet hn hper
  have hpmin : (p : ℤ) ∈ minSet k n (gen n B) :=
    mem_minSet.mpr ⟨⟨hp0'.le, hpn'⟩, fun s => hh4 ▸ (mem_minSet.mp h0min).2 s⟩
  have hlex := aStar_lex hn hper hpmin
  rw [h0] at hlex
  -- the last block of the two diagrams
  have hlast0 : ∀ r : ℤ, 0 ≤ r → r < p →
      (r + (n - p) ∈ diagramAt n (gen n B) 0 ↔ r ∈ Z₀) := by
    intro r hr0 hrp
    rw [mem_diagramAt, add_zero, ← hBgen _ (by omega) (by omega),
      hagree _ (by omega) (by omega), ← hp (r + (n - p)),
      show r + ((n : ℤ) - p) + p = r + n by ring, hZ.periodic]
    exact and_iff_right ⟨by omega, by omega⟩
  have hlastp : ∀ r : ℤ, 0 ≤ r → r < p →
      (r + (n - p) ∈ diagramAt n (gen n B) p ↔ r ∈ B) := by
    intro r hr0 hrp
    rw [mem_diagramAt, show r + ((n : ℤ) - p) + p = r + n by ring, hper.periodic,
      hBgen r hr0 (by omega)]
    exact and_iff_right ⟨by omega, by omega⟩
  have hwin : ∀ r : ℤ, r ∈ window n Z₀ 0 ↔ (0 ≤ r ∧ r < n) ∧ r ∈ Z₀ := by
    intro r
    rw [mem_window, zero_add]
  -- agreement on `[0, p)` gives equality
  have hfin : (∀ r : ℤ, 0 ≤ r → r < p → (r ∈ Z₀ ↔ r ∈ B)) → B = window n Z₀ 0 := by
    intro hall
    ext r
    rw [hwin]
    constructor
    · intro hr
      have hr' := hBsub r hr
      refine ⟨hr', ?_⟩
      by_cases hrp : r < p
      · exact (hall r hr'.1 hrp).mpr hr
      · exact (hagree r (by omega) hr'.2).mp hr
    · rintro ⟨hr', hr⟩
      by_cases hrp : r < p
      · exact (hall r hr'.1 hrp).mp hr
      · exact (hagree r (by omega) hr'.2).mpr hr
  rcases hlex with heq | ⟨r, hr1, hr2, hr3⟩
  · left
    refine hfin fun r hr0 hrp => ?_
    rw [← hlast0 r hr0 hrp, ← hlastp r hr0 hrp, heq]
  · by_cases hrlt : r < n - p
    · left
      refine hfin fun s hs0 hsp => ?_
      rw [← hlast0 s hs0 hsp, ← hlastp s hs0 hsp]
      exact hr3 _ (by omega)
    · right
      have hrn := (mem_diagramAt.mp hr1).1
      have hreq : r - (n - p) + (n - p) = r := by ring
      have ht1 : r - (n - p) ∈ B := by
        rw [← hlastp _ (by omega) (by omega), hreq]
        exact hr1
      have ht2 : r - (n - p) ∉ Z₀ := by
        rw [← hlast0 _ (by omega) (by omega), hreq]
        exact hr2
      refine ⟨r - (n - p), ht1, fun hmem => ht2 ((hwin _).mp hmem).2, fun s hs => ?_⟩
      rw [hwin]
      by_cases hsn : s < n
      · rw [and_iff_right ⟨by omega, hsn⟩]
        by_cases hsp : s < p
        · rw [← hlast0 s (by omega) hsp, ← hlastp s (by omega) hsp]
          exact hr3 _ (by omega)
        · exact (hagree s (by omega) hsn).symm
      · constructor
        · rintro ⟨⟨_, hlt⟩, _⟩
          exact absurd hlt hsn
        · intro hmem
          exact absurd (hBsub s hmem).2 hsn

/-- Proposition 4.4 = Theorem 1.2(3): for every `(k, n)` and every short diagram, a BASE vertex
`B ≠ W(Z₀, 0)` with `a*(Z_B) = 0` reachable from `H₀` is lexicographically larger than the
starting diagram. -/
theorem prop_4_4_proof (hk : 0 < k) (hkn : k < n) {Z₀ : Set ℤ} (hZ : IsShort k n Z₀)
    {B : Finset ℤ} (hB : Reaches k n (startVertex n Z₀) B) (hbase : IsBase k n B)
    (h0 : aStar k n (gen n B) = 0) :
    B = window n Z₀ 0 ∨ LexLT (window n Z₀ 0) B := by
  have hn : 0 < n := hk.trans hkn
  obtain ⟨hp0, hpn, hp⟩ := hZ.periodicSet.period_spec hn
  obtain ⟨hSbox, hShead, hSmin, hpp, hSlow⟩ := startVertex_head_proof hk hkn hZ
  have hBbox := dominance_inBox_of_reaches hk hkn hSbox hB
  have hBmin : minZ B = 0 := hbase.trans h0
  have hp0' : (0 : ℤ) < period Z₀ := by exact_mod_cast hp0
  rcases Relation.ReflTransGen.cases_tail hB with heq | ⟨H, hSH, hE⟩
  · rw [heq] at hBmin
    omega
  have hHbox := dominance_inBox_of_reaches hk hkn hSbox hSH
  obtain ⟨hHh, hnH, hHrange, hBeq⟩ := dominance_last_edge hk hkn hHbox hE hbase h0
  have hgen : gen n B = gen n H := by
    rw [hBeq]
    exact dominance_gen_eq hn hHbox.config hnH
  -- `m(H) = 0`
  have hHper := hHbox.config.gen_periodic hn
  have h0H : aStar k n (gen n H) = 0 := hgen ▸ h0
  have h0min : (0 : ℤ) ∈ minSet k n (gen n H) := h0H ▸ aStar_mem_minSet hn hHper
  have hHlow : lowMin k n H = 0 := by
    refine minZ_eq (mem_filter.mpr ⟨h0min, ?_⟩) fun x hx => ?_
    · have hHh' : aStar k n (gen n H) < minZ H := hHh
      omega
    · exact (mem_minSet.mp (mem_filter.mp hx).1).1.1
  -- compare the words
  have hlyap := dominance_lyapunov_le hk hkn hSbox hShead hHh hSH
  have hword : toLex (revWord n 0 (startVertex n Z₀)) ≤ toLex (revWord n 0 H) := by
    unfold lyapunov at hlyap
    rw [hSlow, hHlow, Prod.Lex.toLex_le_toLex] at hlyap
    rcases hlyap with hlt | ⟨_, hle⟩
    · exact absurd hlt (lt_irrefl _)
    · rw [Prod.Lex.toLex_le_toLex] at hle
      rcases hle with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
  have hmemB : ∀ r : ℤ, 0 < r → r < n → (r ∈ H ↔ r ∈ B) := by
    intro r hr0 hrn
    rw [hBeq, mem_insert, mem_erase]
    constructor
    · exact fun hr => Or.inr ⟨by omega, hr⟩
    · rintro (hr | ⟨_, hr⟩)
      · omega
      · exact hr
  have hBsub : ∀ r ∈ B, 0 ≤ r ∧ r < n := by
    intro r hr
    rw [hBeq, mem_insert, mem_erase] at hr
    rcases hr with hr | ⟨hne, hr⟩
    · omega
    · have := hHrange r hr
      omega
  have hmemS : ∀ r : ℤ, period Z₀ ≤ r → r < n → (r ∈ startVertex n Z₀ ↔ r ∈ Z₀) := by
    intro r hr1 hr2
    unfold startVertex
    rw [mem_window]
    exact and_iff_right ⟨hr1, by omega⟩
  have hBgen : ∀ r : ℤ, 0 ≤ r → r < n → (r ∈ B ↔ r ∈ gen n B) := by
    intro r hr0 hrn
    exact hBbox.config.mem_iff hk (by omega) (by omega)
  have hagree_case : (∀ r : ℤ, period Z₀ ≤ r → r < n →
      (r ∈ startVertex n Z₀ ↔ r ∈ H)) → B = window n Z₀ 0 ∨ LexLT (window n Z₀ 0) B := by
    intro hall
    refine dominance_of_agree hn hZ.periodicSet hp0 hpn hp hpp hBbox.config hBgen hBsub h0 ?_
    intro r hr1 hr2
    rw [← hmemB r (by omega) hr2, ← hall r hr1 hr2, hmemS r hr1 hr2]
  rcases dominance_of_revWord_le hword with hall | ⟨r, hr0, hrn, hrH, hrS, hrall⟩
  · exact hagree_case fun r hr1 hr2 => hall r (by omega) hr2
  · by_cases hrp : r < period Z₀
    · exact hagree_case fun s hs1 hs2 => hrall s (by omega) hs2
    · right
      have hrp' : (period Z₀ : ℤ) ≤ r := by omega
      refine ⟨r, (hmemB r (by omega) hrn).mp hrH, fun hmem => ?_, fun s hs => ?_⟩
      · exact hrS ((hmemS r hrp' hrn).mpr (mem_window.mp hmem).2)
      · rw [mem_window, zero_add]
        by_cases hsn : s < n
        · rw [and_iff_right ⟨by omega, hsn⟩, ← hmemS s (by omega) hsn, hrall s hs hsn,
            hmemB s (by omega) hsn]
        · constructor
          · rintro ⟨⟨_, hlt⟩, _⟩
            exact absurd hlt hsn
          · intro hmem
            exact absurd (hBsub s hmem).2 hsn

end ResidualGrassmannian
