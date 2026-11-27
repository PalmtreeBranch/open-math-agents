import OMAStatements.S_oeis_a288231
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Proof by Herman Palmgren (@PalmtreeBranch), using Codex.
-- Source: https://oeis.org/A288231

/-! This proof applies the growth bound for all slopes from 3/2 (inclusive) to 5/3
(exclusive), proved by Herman Palmgren using Codex for OEIS A288229.
The argument is included here so the project can check this file independently.
https://github.com/PalmtreeBranch/open-math-agents/blob/2418d563c469124d624aecc6f5d999076c4bcba8/proofs/oeis-a288229.lean -/

namespace KimberlingA288231Growth

open OMA.S_oeis_a288231 PowerSeries

private noncomputable def gap (r : ℝ) (n : ℕ) : ℚ := weight r (n + 1) - weight r n

private theorem floor_data (r : ℝ) (lo : 3 / 2 ≤ r) (hi : r < 5 / 3) :
    weight r 0 = 1 ∧ weight r 1 = 3 ∧ weight r 2 = 4 ∧ weight r 3 = 6 := by
  have w0 : ⌊r⌋ = (1 : ℤ) := Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
  have w1 : ⌊2*r⌋ = (3 : ℤ) := Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
  have w2 : ⌊3*r⌋ = (4 : ℤ) := Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
  have w3 : ⌊4*r⌋ = (6 : ℤ) := Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
  norm_num [weight, w0, w1, w2, w3]

private theorem gap_bounds (r : ℝ) (lo : 3 / 2 ≤ r) (hi : r < 5 / 3) (k : ℕ) :
    1 ≤ gap r k ∧ gap r k ≤ 2 := by
  let x : ℝ := ((k : ℝ) + 1) * r
  have hl := Int.floor_mono (show x + ((1 : ℤ) : ℝ) ≤ x + r by norm_num; linarith)
  have hh := Int.floor_mono (show x + r ≤ x + ((2 : ℤ) : ℝ) by norm_num; linarith)
  rw [Int.floor_add_intCast] at hl hh
  have sh : (((k + 1 : ℕ) : ℝ) + 1) * r = x + r := by dsimp [x]; push_cast; ring
  unfold gap weight
  rw [sh]
  change 1 ≤ (⌊x+r⌋ : ℚ) - (⌊x⌋ : ℚ) ∧ (⌊x+r⌋ : ℚ) - (⌊x⌋ : ℚ) ≤ 2
  constructor <;> exact_mod_cast (by omega : _)

private noncomputable def linear (q : ℚ) : PowerSeries ℚ := 1 + C q * X

private theorem linear_zero (q : ℚ) (f : PowerSeries ℚ) :
    coeff 0 (linear q * f) = coeff 0 f := by
  rw [linear, add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_zero_X_mul]
  ring

private theorem linear_succ (q : ℚ) (f : PowerSeries ℚ) (n : ℕ) :
    coeff (n+1) (linear q * f) = coeff (n+1) f + q * coeff n f := by
  rw [linear, add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul]

/-- The coefficients of the numerator of the auxiliary series. -/
private noncomputable def numerator (r : ℝ) : PowerSeries ℚ :=
  linear (1/2) * (linear 1 * denominator r)

private noncomputable def auxiliary (r : ℝ) : PowerSeries ℚ :=
  (linear (-(3/2)))⁻¹ * numerator r

private theorem lin_cancel :
    linear (-(3/2)) * (linear (-(3/2)))⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp [linear]

private theorem aux_id (r : ℝ) : linear (-(3/2)) * auxiliary r = numerator r := by
  rw [auxiliary, ← mul_assoc, lin_cancel, one_mul]

private theorem aux_succ (r : ℝ) (n : ℕ) :
    coeff (n+1) (auxiliary r) = 3/2 * coeff n (auxiliary r) + coeff (n+1) (numerator r) := by
  have h := congrArg (fun f : PowerSeries ℚ => coeff (n+1) f) (aux_id r)
  change coeff (n+1) (linear (-(3/2)) * auxiliary r) = _ at h
  rw [linear_succ] at h
  linarith

private theorem first_gap (r : ℝ) (n : ℕ) :
    coeff (n+1) (linear 1 * denominator r) = (-1 : ℚ)^(n+1) * gap r n := by
  rw [linear_succ]
  simp only [denominator, coeff_mk, gap, pow_succ]
  ring

private theorem numerator_coeff (r : ℝ) (n : ℕ) :
    coeff (n+2) (numerator r) = (-1 : ℚ)^(n+2) * (gap r (n+1) - gap r n / 2) := by
  rw [numerator, linear_succ, first_gap, first_gap]
  simp only [pow_succ]
  ring

private theorem numerator_even (r : ℝ) (lo : 3/2 ≤ r) (hi : r < 5/3) (k : ℕ) :
    coeff (2*k+2) (numerator r) ≤ 3/2 := by
  rw [numerator_coeff, pow_add, pow_mul]
  norm_num
  have h₁ := (gap_bounds r lo hi (2*k+1)).2
  have h₂ := (gap_bounds r lo hi (2*k)).1
  linarith

private theorem numerator_odd (r : ℝ) (lo : 3/2 ≤ r) (hi : r < 5/3) (k : ℕ) :
    coeff (2*k+3) (numerator r) ≤ 0 := by
  rw [numerator_coeff r (2*k+1)]
  rw [show 2*k+1+2 = 2*k+3 by omega, pow_add, pow_mul]
  norm_num
  have h₁ := (gap_bounds r lo hi (2*k+1+1)).1
  have h₂ := (gap_bounds r lo hi (2*k+1)).2
  linarith

private theorem aux_initial (r : ℝ) (lo : 3/2 ≤ r) (hi : r < 5/3) :
    coeff 0 (auxiliary r) = 1 ∧ coeff 1 (auxiliary r) = 0 ∧
    coeff 2 (auxiliary r) = 0 ∧ coeff 3 (auxiliary r) = -(3/2) ∧
    coeff 4 (auxiliary r) ≤ -(5/4) := by
  obtain ⟨w0,w1,w2,w3⟩ := floor_data r lo hi
  have h0 := congrArg (fun f : PowerSeries ℚ => coeff 0 f) (aux_id r)
  change coeff 0 (linear _ * auxiliary r) = coeff 0 (numerator r) at h0
  simp only [numerator, linear_zero, denominator, coeff_mk, pow_zero, one_mul, w0] at h0
  have h1 := aux_succ r 0
  have h2 := aux_succ r 1
  have h3 := aux_succ r 2
  have h4 := aux_succ r 3
  simp only [numerator, linear_succ, linear_zero, denominator, coeff_mk,
    Nat.reduceAdd, w0, w1, w2, w3] at h1 h2 h3
  have e4 := numerator_coeff r 2
  have g2 : gap r 2 = 2 := by norm_num [gap,w2,w3]
  have g3 := (gap_bounds r lo hi 3).2
  norm_num [g2] at e4
  norm_num at h1 h2 h3 h4
  rw [← coeff_zero_eq_constantCoeff_apply (auxiliary r)] at h1
  exact ⟨h0, by linarith, by linarith, by linarith, by linarith⟩

private theorem aux_pairs (r : ℝ) (lo : 3/2 ≤ r) (hi : r < 5/3) (k : ℕ) :
    coeff (2*k+4) (auxiliary r) ≤ -(5/4) ∧ coeff (2*k+5) (auxiliary r) ≤ -(15/8) := by
  have odd_step (j : ℕ) (bound : coeff (2*j+4) (auxiliary r) ≤ -(5/4)) :
      coeff (2*j+5) (auxiliary r) ≤ -(15/8) := by
    have he := numerator_odd r lo hi (j+1)
    rw [show 2*(j+1)+3 = 2*j+5 by omega] at he
    have step := aux_succ r (2*j+4)
    rw [show 2*j+4+1 = 2*j+5 by omega] at step
    linarith
  induction k with
  | zero =>
    have base := (aux_initial r lo hi).2.2.2.2
    exact ⟨base, odd_step 0 base⟩
  | succ k ih =>
    have he := numerator_even r lo hi (k+2)
    rw [show 2*(k+2)+2 = 2*k+6 by omega] at he
    have step := aux_succ r (2*k+5)
    rw [show 2*k+5+1 = 2*k+6 by omega] at step
    have bound : coeff (2*(k+1)+4) (auxiliary r) ≤ -(5/4) := by
      rw [show 2*(k+1)+4 = 2*k+6 by omega]
      linarith [ih.2]
    exact ⟨bound, odd_step (k+1) bound⟩

private theorem aux_nonpos (r : ℝ) (lo : 3/2 ≤ r) (hi : r < 5/3) (n : ℕ) :
    coeff (n+1) (auxiliary r) ≤ 0 := by
  obtain ⟨_, h1,h2,h3,_⟩ := aux_initial r lo hi
  by_cases small : n < 3
  · have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> norm_num [h1,h2,h3]
  · let k := (n-3)/2
    have pair := aux_pairs r lo hi k
    have cases : n+1=2*k+4 ∨ n+1=2*k+5 := by dsimp [k]; omega
    rcases cases with h | h <;> rw [h] <;> linarith [pair.1, pair.2]

private theorem linear_preserves (q : ℚ) (hq : 0 ≤ q) (f : PowerSeries ℚ)
    (hf : ∀ n, 0 ≤ coeff n f) : ∀ n, 0 ≤ coeff n (linear q * f) := by
  intro n
  cases n with
  | zero => simpa only [linear_zero] using hf 0
  | succ n => rw [linear_succ]; exact add_nonneg (hf _) (mul_nonneg hq (hf _))

private noncomputable def remainder (r : ℝ) := linear (-(3/2)) * (denominator r)⁻¹

private theorem product_nonneg (r : ℝ) (lo : 3/2 ≤ r) (hi : r < 5/3) (n : ℕ) :
    0 ≤ coeff n (auxiliary r * remainder r) := by
  have hd : denominator r * (denominator r)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp [denominator, (floor_data r lo hi).1]
  have hprod : auxiliary r * remainder r = linear (1/2) * linear 1 := by
    calc
      _ = (linear (-(3/2)) * auxiliary r) * (denominator r)⁻¹ := by unfold remainder; ring
      _ = (linear (1/2) * linear 1) * (denominator r * (denominator r)⁻¹) := by rw [aux_id, numerator]; ring
      _ = _ := by rw [hd, mul_one]
  rw [hprod]
  have hOne (j : ℕ) : 0 ≤ coeff j (1 : PowerSeries ℚ) := by rw [coeff_one]; split <;> norm_num
  have h := linear_preserves 1 (by norm_num) _ hOne
  simp only [mul_one] at h
  exact linear_preserves (1/2) (by norm_num) _ h n

private theorem remainder_nonneg (r : ℝ) (lo : 3/2 ≤ r) (hi : r < 5/3) (n : ℕ) :
    0 ≤ coeff n (remainder r) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have nonneg := product_nonneg r lo hi n
    have h0 := (aux_initial r lo hi).1
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at nonneg
    dsimp at nonneg
    simp only [h0, one_mul] at nonneg
    have tail : (∑ k ∈ Finset.range n,
        coeff (k+1) (auxiliary r) * coeff (n-(k+1)) (remainder r)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro k hk
      have hk' := Finset.mem_range.mp hk
      exact mul_nonpos_of_nonpos_of_nonneg (aux_nonpos r lo hi k) (ih _ (by omega))
    linarith

/-- This bound holds throughout the interval in the A078140 guide. -/
theorem three_halves_growth (r : ℝ) (lo : 3/2 ≤ r) (hi : r < 5/3) (n : ℕ) :
    3/2 * a r n ≤ a r (n+1) := by
  have h := remainder_nonneg r lo hi (n+1)
  rw [remainder, linear_succ] at h
  unfold a
  linarith

theorem positive (r : ℝ) (lo : 3/2 ≤ r) (hi : r < 5/3) (n : ℕ) : 0 < a r n := by
  induction n with
  | zero =>
    have hd : constantCoeff (denominator r) = 1 := by
      simp [denominator, (floor_data r lo hi).1]
    simp [a, coeff_zero_eq_constantCoeff_apply, hd]
  | succ n => linarith [three_halves_growth r lo hi n]

theorem increasing (r : ℝ) (lo : 3/2 ≤ r) (hi : r < 5/3) : StrictMono (a r) := by
  apply strictMono_nat_of_lt_succ
  intro n
  linarith [three_halves_growth r lo hi n, positive r lo hi n]

end KimberlingA288231Growth

theorem OMA.solution : type_of% @OMA.S_oeis_a288231.main := by
  have hcube : ((4 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 4 := by
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (x := (4 : ℝ)) (n := 3) (by norm_num) (by decide))
  have hpos := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (1 / 3 : ℝ)
  apply KimberlingA288231Growth.increasing
  · apply (pow_le_pow_iff_left₀ (by norm_num) hpos (by decide : (3 : ℕ) ≠ 0)).mp
    rw [hcube]
    norm_num
  · apply (pow_lt_pow_iff_left₀ hpos (by norm_num) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [hcube]
    norm_num
