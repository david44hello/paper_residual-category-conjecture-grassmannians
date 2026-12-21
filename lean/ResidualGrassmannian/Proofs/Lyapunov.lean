-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Proofs.BoxClosed

/-!
# Strict increase of the Lyapunov triple along paths

Between successive HEAD vertices, each TAIL step deletes a new minimum. The last such
step inserts a point above every one of these deletions and inside the word of the
initial HEAD. This gives strict lexicographic increase even if some earlier insertions
have also changed the word.
-/

@[expose] public section

namespace ResidualGrassmannian

open Finset

variable {k n : ℕ} {H X Y : Finset ℤ}

private theorem path_lowMin_mem (hn : 0 < n) (hx : InBox k n X) (hh : IsHead k n X) :
    lowMin k n X ∈ lowSet k n X :=
  minZ_mem ⟨_, mem_filter.mpr ⟨aStar_mem_minSet hn (hx.config.gen_periodic hn), hh⟩⟩

private theorem path_bit_le {m : ℤ} {i : Fin n}
    (h : m + n - 1 - (i : ℕ) ∈ X → m + n - 1 - (i : ℕ) ∈ Y) :
    revWord n m X i ≤ revWord n m Y i := by
  by_cases hx : m + n - 1 - (i : ℕ) ∈ X
  · simp [revWord, hx, h hx]
  · simp [revWord, hx]

/-- If a point is gained and no larger point in the word is lost, the first bit
that increases precedes every possible decrease. -/
private theorem path_word_lt {m z : ℤ} (hm : m ≤ z) (hz : z < m + n)
    (hx : z ∉ X) (hy : z ∈ Y)
    (keep : ∀ r, z < r → r < m + n → r ∈ X → r ∈ Y) :
    toLex (revWord n m X) < toLex (revWord n m Y) := by
  let j : Fin n := ⟨(m + n - 1 - z).toNat, by omega⟩
  have hj : m + n - 1 - (j : ℕ) = z := by dsimp [j]; omega
  have gain : revWord n m X j < revWord n m Y j := by simp [revWord, hj, hx, hy]
  obtain ⟨i, hi, first⟩ := wellFounded_lt.has_min
    {i : Fin n | revWord n m X i < revWord n m Y i} ⟨j, gain⟩
  have hij : i ≤ j := le_of_not_gt (first j gain)
  refine ⟨i, fun l hl => ?_, hi⟩
  exact le_antisymm (path_bit_le (keep _ (by omega) (by omega)))
    (le_of_not_gt fun h => first l h hl)

/-- Compare the two remaining coordinates at the original lower endpoint.
If the endpoint increases, the first coordinate already suffices. -/
private theorem path_compare (hn : 0 < n) (hy : InBox k n Y) (hh : IsHead k n Y)
    (hlow : ∀ r ∈ lowSet k n Y, lowMin k n H ≤ r)
    (hword : toLex (toLex (revWord n (lowMin k n H) H), -maxZ H) <
      toLex (toLex (revWord n (lowMin k n H) Y), -maxZ Y)) :
    lyapunov k n H < lyapunov k n Y := by
  unfold lyapunov
  refine Prod.Lex.toLex_lt_toLex'.mpr ⟨hlow _ (path_lowMin_mem hn hy hh), ?_⟩
  intro heq
  dsimp only at heq ⊢
  rw [← heq]
  exact hword

/-- Data retained from the last HEAD `H` at the current TAIL `X`. The lower
bound on the low set accounts for all points that can affect the first
coordinate. The surviving points start at the next possible deletion. -/
private structure path_run (k n : ℕ) (H X : Finset ℤ) : Prop where
  nonneg : 0 ≤ lowMin k n H
  bound : lowMin k n H < minZ X
  low : ∀ r ∈ lowSet k n X, lowMin k n H ≤ r
  keep : ∀ r, minZ X ≤ r → r < lowMin k n H + n → r ∈ H → r ∈ X

/-- A HEAD step deletes above the word. If it goes straight to another HEAD,
the word cannot decrease, and the maximum drops strictly. -/
private theorem path_head_step (hk : 0 < k) (hkn : k < n) (hx : InBox k n X)
    (he : HeadEdge k n X Y) :
    (IsHead k n Y → lyapunov k n X < lyapunov k n Y) ∧
    (IsTail k n Y → path_run k n X Y) := by
  have hm := path_lowMin_mem (hk.trans hkn) hx he.1
  have hmax := le_maxZ (box_low_window hk hx hm)
  have hlow : ∀ r ∈ lowSet k n Y, lowMin k n X ≤ r :=
    fun _ hr => minZ_le (thm_2_3_2_head_proof hk hkn hx he hr)
  have keep : ∀ r, r < lowMin k n X + n → r ∈ X → r ∈ Y := by
    obtain ⟨v, _, _, _, rfl⟩ := he.2
    intro r hr hrX
    exact mem_insert_of_mem (mem_erase.mpr ⟨(hr.trans_le hmax).ne, hrX⟩)
  constructor
  · intro hh
    refine path_compare (hk.trans hkn) (thm_2_3_1_proof hk hkn hx (.inr he)) hh hlow ?_
    apply Prod.Lex.toLex_lt_toLex'.mpr
    exact ⟨Pi.toLex_monotone (fun _ => path_bit_le (keep _ (by omega))),
      fun _ => Int.neg_lt_neg (box_head_max_lt he)⟩
  · intro ht
    classical
    obtain ⟨hmin, hlt⟩ := mem_filter.mp hm
    refine ⟨(mem_Ico.mp (mem_filter.mp hmin).1).1, ?_, hlow, fun r _ => keep r⟩
    rwa [box_head_tail_min hk hkn hx he ht]

/-- A TAIL step preserves every original point strictly above the deletion.
On arrival at a HEAD the new point therefore certifies strict increase. -/
private theorem path_tail_step (hk : 0 < k) (hkn : k < n) (hx : InBox k n X)
    (he : TailEdge k n X Y) (run : path_run k n H X) :
    (IsHead k n Y → lyapunov k n H < lyapunov k n Y) ∧
    (IsTail k n Y → path_run k n H Y) := by
  have hlow : ∀ r ∈ lowSet k n Y, lowMin k n H ≤ r := by
    intro r hr
    rcases lt_or_ge r (minZ X) with h | h
    · exact run.low r (thm_2_3_2_tail_proof hk hkn hx he (mem_filter.mpr ⟨hr, h⟩))
    · exact run.bound.le.trans h
  have keep : ∀ r, minZ X < r → r < lowMin k n H + n → r ∈ H → r ∈ Y := by
    obtain ⟨v, _, _, _, rfl⟩ := he.2
    intro r hr hrn hrH
    exact mem_insert_of_mem (mem_erase.mpr ⟨hr.ne', run.keep r hr.le hrn hrH⟩)
  constructor
  · intro hh
    refine path_compare (hk.trans hkn) (thm_2_3_1_proof hk hkn hx (.inl he)) hh hlow ?_
    obtain ⟨z, hzY, hxz, hzn, hzX⟩ := box_tail_head_insert hk hkn hx he hh
    have hzm : z < lowMin k n H + n := hzn.trans_le (le_add_of_nonneg_left run.nonneg)
    have hzH : z ∉ H := fun h => hzX (run.keep z hxz.le hzm h)
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl
      (path_word_lt (run.bound.trans hxz).le hzm hzH hzY (fun r hr => keep r (hxz.trans hr))))
  · intro _
    have hxy := box_tail_min_lt hk hx he
    exact ⟨run.nonneg, run.bound.trans hxy, hlow, fun r hr => keep r (hxy.trans_le hr)⟩

/-- Keep the last HEAD before the endpoint. A new HEAD starts the next
segment with a strictly larger triple. -/
private theorem path_last_head (hk : 0 < k) (hkn : k < n) (hx : InBox k n X)
    (h1 : IsHead k n X) (path : Relation.TransGen (Edge k n) X Y) :
    InBox k n Y ∧ ∃ H, lyapunov k n X ≤ lyapunov k n H ∧
      (IsHead k n Y → lyapunov k n H < lyapunov k n Y) ∧
      (IsTail k n Y → path_run k n H Y) := by
  induction path with
  | single he =>
    refine ⟨thm_2_3_1_proof hk hkn hx he, X, le_rfl, ?_⟩
    rcases he with ht | hh
    · exact (lt_asymm h1 ht.1).elim
    · exact path_head_step hk hkn hx hh
  | @tail T Y _ he ih =>
    obtain ⟨ht, H, hXH, head, tail⟩ := ih
    refine ⟨thm_2_3_1_proof hk hkn ht he, ?_⟩
    rcases he with e | e
    · exact ⟨H, hXH, path_tail_step hk hkn ht e (tail e.1)⟩
    · exact ⟨T, hXH.trans (head e.1).le, path_head_step hk hkn ht e⟩

/-- The Lyapunov triple strictly increases from `X` to `Y` for every nonempty path in the
invariant box between HEAD vertices `X` and `Y`. -/
theorem lyapunov_strict (hk : 0 < k) (hkn : k < n) (hx : InBox k n X)
    (h1 : IsHead k n X) (h2 : IsHead k n Y) (path : Relation.TransGen (Edge k n) X Y) :
    lyapunov k n X < lyapunov k n Y := by
  obtain ⟨_, _, hle, head, _⟩ := path_last_head hk hkn hx h1 path
  exact hle.trans_lt (head h2)

/-- Theorem 2.3(3): the Lyapunov triple strictly increases along every HEAD-to-HEAD edge. -/
theorem thm_2_3_3_edge_proof (hk : 0 < k) (hkn : k < n) {H₁ H₂ : Finset ℤ} (h₁ : InBox k n H₁)
    (hE : HeadEdge k n H₁ H₂) (h₂ : IsHead k n H₂) :
    lyapunov k n H₁ < lyapunov k n H₂ := by
  exact lyapunov_strict hk hkn h₁ hE.1 h₂ (.single (.inr hE))

/-- Theorem 2.3(3): the Lyapunov triple strictly increases along every path
`H₁ → T₀ → ⋯ → T_r → H₂` from a HEAD vertex to a HEAD vertex through TAIL vertices. -/
theorem thm_2_3_3_path_proof (hk : 0 < k) (hkn : k < n) {H₁ T H₂ : Finset ℤ} (h₁ : InBox k n H₁)
    (hE : HeadEdge k n H₁ T) (hT : Relation.TransGen (TailEdge k n) T H₂)
    (h₂ : IsHead k n H₂) :
    lyapunov k n H₁ < lyapunov k n H₂ := by
  have ht : Relation.TransGen (Edge k n) T H₂ :=
    Relation.TransGen.mono (show TailEdge k n ≤ Edge k n from fun _ _ h => .inl h) _ _ hT
  exact lyapunov_strict hk hkn h₁ hE.1 h₂ (.head (.inr hE) ht)

end ResidualGrassmannian
