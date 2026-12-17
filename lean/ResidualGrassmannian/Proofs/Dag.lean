-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Proofs.Basic
public import ResidualGrassmannian.Proofs.BoxClosed
public import ResidualGrassmannian.Proofs.Lyapunov

@[expose] public section

namespace ResidualGrassmannian

open Finset

variable {k n : ℕ}

/-! ## The box is finite -/

theorem dag_box_finite (hk : 0 < k) : {X | InBox k n X}.Finite := by
  refine Set.Finite.subset (Finset.finite_toSet (Finset.Ico (0 : ℤ) (2 * n)).powerset) ?_
  intro X hX
  have hX' : InBox k n X := hX
  obtain ⟨c, hc, hmin⟩ := hX'.meets
  have hcn := (mem_minSet.1 hc).1.2
  have h0 := hX'.nonneg
  refine Finset.mem_coe.2 (Finset.mem_powerset.2 fun x hx => Finset.mem_Ico.2 ?_)
  have h1 := minZ_le hx
  have h2 := hX'.config.lt_minZ_add hk hx
  omega

/-! ## There are no directed cycles -/

/-- A TAIL edge raises the minimum. -/
theorem dag_tailEdge_minZ_lt {X Y : Finset ℤ} (hXY : TailEdge k n X Y) : minZ X < minZ Y := by
  obtain ⟨-, z, hz, -, -, rfl⟩ := hXY
  rcases Finset.mem_insert.1 (minZ_mem (Finset.insert_nonempty z (X.erase (minZ X)))) with h | h
  · rw [h]; exact hz
  · obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 h
    exact lt_of_le_of_ne (minZ_le hmem) hne.symm

theorem dag_tailPath_minZ_lt {X Y : Finset ℤ} (hXY : Relation.TransGen (TailEdge k n) X Y) :
    minZ X < minZ Y := by
  induction hXY with
  | single h => exact dag_tailEdge_minZ_lt h
  | tail _ h ih => exact ih.trans (dag_tailEdge_minZ_lt h)

/-- The box is closed under directed paths. -/
theorem dag_reaches_inBox (hk : 0 < k) (hkn : k < n) {X Y : Finset ℤ} (hX : InBox k n X)
    (hXY : Reaches k n X Y) : InBox k n Y := by
  induction hXY with
  | refl => exact hX
  | tail _ h ih => exact thm_2_3_1_proof hk hkn ih h

/-- A directed path either consists of TAIL edges or passes through a HEAD vertex before its
last edge. -/
theorem dag_path_cases {X Y : Finset ℤ} (hXY : Relation.TransGen (Edge k n) X Y) :
    Relation.TransGen (TailEdge k n) X Y ∨
      ∃ H, IsHead k n H ∧ Reaches k n X H ∧ Relation.TransGen (Edge k n) H Y := by
  induction hXY with
  | single h =>
    rcases h with h | h
    · exact Or.inl (.single h)
    · exact Or.inr ⟨X, h.1, .refl, .single (Or.inr h)⟩
  | tail hpath h ih =>
    rcases ih with ih | ⟨H, hH, h1, h2⟩
    · rcases h with h | h
      · exact Or.inl (ih.tail h)
      · exact Or.inr ⟨_, h.1, hpath.to_reflTransGen, .single (Or.inr h)⟩
    · exact Or.inr ⟨H, hH, h1, h2.tail h⟩

/-- The Lyapunov triple increases from a HEAD vertex to the next HEAD vertex of a path. -/
theorem dag_lyapunov_lt (hk : 0 < k) (hkn : k < n) {H T Y : Finset ℤ} (hH : InBox k n H)
    (hE : HeadEdge k n H T) (hT : Relation.ReflTransGen (TailEdge k n) T Y)
    (hY : IsHead k n Y) : lyapunov k n H < lyapunov k n Y := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 hT with h | h
  · subst h
    exact thm_2_3_3_edge_proof hk hkn hH hE hY
  · exact thm_2_3_3_path_proof hk hkn hH hE h hY

/-- The last HEAD edge on a path that starts at a HEAD vertex `H`: it leaves a HEAD vertex whose
Lyapunov triple is at least that of `H`, and only TAIL edges follow it. -/
theorem dag_last_head (hk : 0 < k) (hkn : k < n) {H Y : Finset ℤ} (hbox : InBox k n H)
    (hH : IsHead k n H) (hHY : Relation.TransGen (Edge k n) H Y) :
    ∃ H' T, InBox k n H' ∧ lyapunov k n H ≤ lyapunov k n H' ∧ HeadEdge k n H' T ∧
      Relation.ReflTransGen (TailEdge k n) T Y := by
  induction hHY with
  | single h =>
    rcases h with h | h
    · exact absurd h.1 (lt_asymm hH)
    · exact ⟨H, _, hbox, le_rfl, h, .refl⟩
  | tail hpath h ih =>
    obtain ⟨H', T, hbox', hle, hE, hT⟩ := ih
    rcases h with h | h
    · exact ⟨H', T, hbox', hle, hE, hT.tail h⟩
    · exact ⟨_, _, dag_reaches_inBox hk hkn hbox hpath.to_reflTransGen,
        hle.trans (dag_lyapunov_lt hk hkn hbox' hE hT h.1).le, h, .refl⟩

theorem dag_no_head_cycle (hk : 0 < k) (hkn : k < n) {H : Finset ℤ} (hbox : InBox k n H)
    (hH : IsHead k n H) : ¬ Relation.TransGen (Edge k n) H H := by
  intro hcyc
  obtain ⟨H', T, hbox', hle, hE, hT⟩ := dag_last_head hk hkn hbox hH hcyc
  exact absurd (dag_lyapunov_lt hk hkn hbox' hE hT hH) (not_lt.2 hle)

theorem dag_acyclic (hk : 0 < k) (hkn : k < n) {X : Finset ℤ} (hX : InBox k n X) :
    ¬ Relation.TransGen (Edge k n) X X := by
  intro hcyc
  rcases dag_path_cases hcyc with h | ⟨H, hH, h1, h2⟩
  · exact lt_irrefl _ (dag_tailPath_minZ_lt h)
  · exact dag_no_head_cycle hk hkn (dag_reaches_inBox hk hkn hX h1) hH (h2.trans_left h1)

/-! ## The sinks -/

/-- Replacing the minimum by its translate by `n` is an edge out of every TAIL vertex. -/
theorem dag_tail_has_edge (hk : 0 < k) (hkn : k < n) {X : Finset ℤ} (hX : IsConfig k n X)
    (hT : IsTail k n X) : ∃ Y, Edge k n X Y :=
  ⟨_, Or.inl ⟨hT, minZ X + n, by omega, le_rfl,
    fun hmem => lt_irrefl _ (hX.lt_minZ_add hk hmem), rfl⟩⟩

/-- Replacing the maximum by its translate by `-n` is an edge out of every HEAD vertex. -/
theorem dag_head_has_edge (hk : 0 < k) (hkn : k < n) {X : Finset ℤ} (hX : IsConfig k n X)
    (hH : IsHead k n X) : ∃ Y, Edge k n X Y := by
  refine ⟨_, Or.inr ⟨hH, maxZ X - n, le_rfl, by omega, fun hmem => ?_, rfl⟩⟩
  have := hX.span _ hmem _ (maxZ_mem (hX.nonempty hk))
  omega

theorem dag_sink_iff (hk : 0 < k) (hkn : k < n) {X : Finset ℤ} (hX : IsConfig k n X) :
    (∀ Y, ¬ Edge k n X Y) ↔ IsBase k n X := by
  constructor
  · intro hsink
    rcases lt_trichotomy (minZ X) (aStar k n (gen n X)) with h | h | h
    · obtain ⟨Y, hY⟩ := dag_tail_has_edge hk hkn hX h
      exact absurd hY (hsink Y)
    · exact h
    · obtain ⟨Y, hY⟩ := dag_head_has_edge hk hkn hX h
      exact absurd hY (hsink Y)
  · intro hbase Y hY
    have hbase' : minZ X = aStar k n (gen n X) := hbase
    rcases hY with h | h
    · exact absurd hbase' (ne_of_lt h.1)
    · exact absurd hbase' (ne_of_gt h.1)

/-- Theorem 2.3(4), combinatorial part: the box is finite, the reduction graph on it has no
directed cycle, and its sinks are exactly the BASE vertices. -/
theorem thm_2_3_4_dag_proof (hk : 0 < k) (hkn : k < n) :
    {X | InBox k n X}.Finite ∧
      (∀ X, InBox k n X → ¬ Relation.TransGen (Edge k n) X X) ∧
      ∀ X, InBox k n X → ((∀ Y, ¬ Edge k n X Y) ↔ IsBase k n X) :=
  ⟨dag_box_finite hk, fun _ hX => dag_acyclic hk hkn hX, fun _ hX => dag_sink_iff hk hkn hX.config⟩

end ResidualGrassmannian
