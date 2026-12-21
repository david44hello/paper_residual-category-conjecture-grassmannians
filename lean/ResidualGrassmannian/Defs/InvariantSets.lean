-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Defs.Graph

/-!
# The suffix set (edge-invariant for `0 < k < n` and `IsShort`) and the block set (edge-invariant under `ExtremalBlock`)
-/

@[expose] public section

namespace ResidualGrassmannian

/-- The set `𝒥(Z₀)`: vertices `X` of the box with `min X ≤ c_max` and `X ⊇ Z₀ ∩ [c_max, n - 1]`. -/
def suffixSet (k n : ℕ) (Z₀ : Set ℤ) : Set (Finset ℤ) :=
  {X | InBox k n X ∧ minZ X ≤ cMax k n Z₀ ∧ ∀ r ∈ Z₀, cMax k n Z₀ ≤ r → r < n → r ∈ X}

/-- The set `𝒥_p(Z₀)`, with `p` the minimal period of `Z₀`: vertices `X` of the box with
`min X ≤ n - p` and `X ⊇ Z₀ ∩ [n - p, n - 1]`. -/
def blockSet (k n : ℕ) (Z₀ : Set ℤ) : Set (Finset ℤ) :=
  {X | InBox k n X ∧ minZ X ≤ n - period Z₀ ∧
    ∀ r ∈ Z₀, (n : ℤ) - period Z₀ ≤ r → r < n → r ∈ X}

end ResidualGrassmannian
