-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ResidualGrassmannian.Proofs.Basic
public import ResidualGrassmannian.Proofs.MinLex
public import ResidualGrassmannian.Defs.Derived
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# The length of the residual collection

The pairs `(μ, i)` with `μ` short and `0 ≤ i < o(μ)` correspond to the periodic sets whose minimal
period is less than `n`. These are counted by Moebius inversion: for `d ∣ gcd(k, n)` the periodic
sets of type `(k, n)` with the period `n / d` are the periodic sets of type `(k / d, n / d)`.
-/

@[expose] public section

namespace ResidualGrassmannian

open Finset

variable {k n : ℕ}

/-- The sum of the Moebius function over the divisors of `e`. -/
theorem length_sum_divisors (e : ℕ) :
    ∑ d ∈ e.divisors, ArithmeticFunction.moebius d = if e = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

/-- The sum of the Moebius function over the divisors `d > 1` of `e`, for a divisor `e` of `g`. -/
theorem length_sum_erase {g e : ℕ} (hg : g ≠ 0) (he : e ∣ g) :
    ∑ d ∈ g.divisors.erase 1, (if d ∣ e then ArithmeticFunction.moebius d else 0) =
      if e = 1 then 0 else -1 := by
  have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero hg he
  have hset : (g.divisors.erase 1).filter (· ∣ e) = e.divisors.erase 1 := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2, he0⟩
    · rintro ⟨h1, h2, -⟩
      exact ⟨⟨h1, h2.trans he, hg⟩, h2⟩
  have h1 : (1 : ℕ) ∈ e.divisors := Nat.one_mem_divisors.2 he0
  have h2 := Finset.add_sum_erase e.divisors (fun d => ArithmeticFunction.moebius d) h1
  rw [length_sum_divisors] at h2
  simp only [ArithmeticFunction.moebius_apply_one] at h2
  rw [← Finset.sum_filter, hset]
  split_ifs at h2 ⊢ <;> omega

/-- The number of minimal periods in `n` divides `k`. -/
theorem length_index_dvd (hn : 0 < n) {Z : Set ℤ} (hZ : IsPeriodicSet k n Z) :
    n / period Z ∣ Nat.gcd k n := by
  obtain ⟨-, hpn, hper⟩ := hZ.period_spec hn
  have hmul : n / period Z * period Z = n := Nat.div_mul_cancel hpn
  refine Nat.dvd_gcd ?_ (Nat.div_dvd_of_dvd hpn)
  have h1 := basic_count_mul hper 0 (n / period Z)
  have h2 : ((n / period Z : ℕ) : ℤ) * (period Z : ℤ) = n := by exact_mod_cast hmul
  rw [h2, zero_add, hZ.card] at h1
  exact Int.natCast_dvd_natCast.1 ⟨_, h1⟩

/-- The periodic sets of type `(d j, d m)` for which `d` divides the number of minimal periods are
the periodic sets of type `(j, m)`. -/
theorem length_periodicSet_iff {d j m : ℕ} (hd : 0 < d) (hm : 0 < m) {Z : Set ℤ} :
    (IsPeriodicSet (d * j) (d * m) Z ∧ d ∣ d * m / period Z) ↔ IsPeriodicSet j m Z := by
  have hdm : 0 < d * m := Nat.mul_pos hd hm
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  constructor
  · rintro ⟨hZ, c, hc⟩
    obtain ⟨-, hpn, hper⟩ := hZ.period_spec hdm
    have h1 : d * m / period Z * period Z = d * m := Nat.div_mul_cancel hpn
    rw [hc, mul_assoc] at h1
    have h2 : c * period Z = m := Nat.eq_of_mul_eq_mul_left hd h1
    have h3 : (m : ℤ) = c * period Z := by exact_mod_cast h2.symm
    have hperm : ∀ r : ℤ, r + m ∈ Z ↔ r ∈ Z := fun r => by
      rw [h3]
      exact basic_mem_add_mul hper r c
    refine ⟨hperm, ?_⟩
    have h4 := basic_count_mul hperm 0 d
    have h5 := hZ.card
    push_cast at h5
    rw [zero_add, zero_add, h5] at h4
    exact (mul_left_cancel₀ hd' h4).symm
  · intro hZ
    have hdZ : IsPeriodicSet (d * j) (d * m) Z := by
      refine ⟨fun r => ?_, ?_⟩
      · push_cast
        exact hZ.mem_add_mul r d
      · have h4 := basic_count_mul hZ.periodic 0 d
        rw [zero_add, zero_add, hZ.card] at h4
        push_cast
        exact h4
    refine ⟨hdZ, ?_⟩
    obtain ⟨hp, hpm, -⟩ := hZ.period_spec hm
    rw [Nat.mul_div_assoc d hpm]
    exact dvd_mul_right d _

/-- The periodic sets of type `(k, n)` form a finite set. -/
theorem length_finite (hkn : k < n) : {Z : Set ℤ | IsPeriodicSet k n Z}.Finite := by
  apply Set.finite_of_ncard_pos
  rw [lemma_2_2_1_card_proof (by omega)]
  exact Nat.choose_pos hkn.le

/-- The pairs `(μ, i)` with `μ` short and `0 ≤ i < o(μ)` are as many as the periodic sets with
minimal period less than `n`. -/
theorem length_residualIndex (hk : 0 < k) (hkn : k < n) :
    (residualIndex k n).ncard = {Z : Set ℤ | IsPeriodicSet k n Z ∧ period Z < n}.ncard := by
  have hn : 0 < n := by omega
  have hbij := lemma_2_2_1_generators_proof hk hkn
  have hper : ∀ Z : Set ℤ, IsPeriodicSet k n Z →
      period (gen n (diagramAt n Z (aStar k n Z))) = period Z := fun Z hZ =>
    minlex_period_translate (minlex_mem_gen_diagramAt hn hZ (aStar k n Z))
  symm
  refine Set.BijOn.ncard_eq (f := fun Z : Set ℤ => (diagramAt n Z (aStar k n Z), aStar k n Z))
    ⟨?_, hbij.injOn.mono fun Z hZ => hZ.1, ?_⟩
  · rintro Z ⟨hZ, hlt⟩
    obtain ⟨h1, h2, h3⟩ := hbij.mapsTo hZ
    refine ⟨⟨h1, ?_⟩, h2, h3⟩
    dsimp only
    rw [hper Z hZ]
    exact hlt
  · rintro q ⟨⟨h1, hlt⟩, h2, h3⟩
    obtain ⟨Z, hZ, rfl⟩ := hbij.surjOn ⟨h1, h2, h3⟩
    refine ⟨Z, ⟨hZ, ?_⟩, rfl⟩
    dsimp only at hlt
    rwa [hper Z hZ] at hlt

open scoped Classical in
/-- For `d ∣ gcd(k, n)` there are `binom(n / d, k / d)` periodic sets of type `(k, n)` for which `d`
divides the number of minimal periods. -/
theorem length_card_filter (hkn : k < n) {d : ℕ} (hd : d ∣ Nat.gcd k n) :
    (((length_finite hkn).toFinset.filter fun Z => d ∣ n / period Z).card) =
      (n / d).choose (k / d) := by
  have hn : 0 < n := by omega
  obtain ⟨j, hj⟩ := hd.trans (Nat.gcd_dvd_left k n)
  obtain ⟨m, hm⟩ := hd.trans (Nat.gcd_dvd_right k n)
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_mul] at hm
    omega
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hm
    omega
  rw [show n / d = m by rw [hm]; exact Nat.mul_div_cancel_left m hd0,
    show k / d = j by rw [hj]; exact Nat.mul_div_cancel_left j hd0,
    ← lemma_2_2_1_card_proof hm0, ← Set.ncard_coe_finset]
  congr 1
  ext Z
  rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    Set.mem_ofPred_eq, ← length_periodicSet_iff hd0 hm0, ← hj, ← hm]

/-- The length of the residual collection: the number of pairs `(μ, i)` with `μ` short and
`0 ≤ i < o(μ)` is `R_{k,n} = - ∑_{d ∣ gcd(k,n), d > 1} μ(d) binom(n/d, k/d)`. -/
theorem residual_length_proof (hk : 0 < k) (hkn : k < n) :
    ((residualIndex k n).ncard : ℤ) =
      - ∑ d ∈ (Nat.gcd k n).divisors.erase 1,
          ArithmeticFunction.moebius d * ((n / d).choose (k / d) : ℤ) := by
  classical
  have hn : 0 < n := by omega
  have hg : Nat.gcd k n ≠ 0 := (Nat.gcd_pos_of_pos_left n hk).ne'
  set T := (length_finite hkn).toFinset with hT
  have hmemT : ∀ Z, Z ∈ T ↔ IsPeriodicSet k n Z := fun Z => by
    rw [hT, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hleft : (residualIndex k n).ncard = (T.filter fun Z => period Z < n).card := by
    rw [length_residualIndex hk hkn, ← Set.ncard_coe_finset]
    congr 1
    ext Z
    rw [Finset.mem_coe, Finset.mem_filter, hmemT, Set.mem_ofPred_eq]
  have hterm : ∀ d ∈ (Nat.gcd k n).divisors.erase 1,
      ArithmeticFunction.moebius d * ((n / d).choose (k / d) : ℤ) =
        ∑ Z ∈ T, if d ∣ n / period Z then ArithmeticFunction.moebius d else 0 := by
    intro d hd
    rw [← length_card_filter hkn (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hinner : ∀ Z ∈ T, ∑ d ∈ (Nat.gcd k n).divisors.erase 1,
      (if d ∣ n / period Z then ArithmeticFunction.moebius d else 0) =
        -(if period Z < n then 1 else 0) := by
    intro Z hZ
    rw [hmemT] at hZ
    obtain ⟨hp, hpn, -⟩ := hZ.period_spec hn
    have hmul : n / period Z * period Z = n := Nat.div_mul_cancel hpn
    have hle := Nat.le_of_dvd hn hpn
    rw [length_sum_erase hg (length_index_dvd hn hZ)]
    by_cases h1 : n / period Z = 1
    · rw [h1, one_mul] at hmul
      rw [ite_eq_left h1, ite_eq_right (by omega), neg_zero]
    · have hlt : period Z < n := by
        refine lt_of_le_of_ne hle fun h => h1 ?_
        rw [h]
        exact Nat.div_self hn
      rw [ite_eq_right h1, ite_eq_left hlt]
  rw [hleft, Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.sum_congr rfl hinner,
    Finset.sum_neg_distrib, neg_neg, Finset.sum_boole]

end ResidualGrassmannian
