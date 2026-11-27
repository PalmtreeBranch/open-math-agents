import OMAStatements.S_oeis_a289245
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Proof by Herman Palmgren (@PalmtreeBranch), using Codex.
-- Source: https://oeis.org/A289245

namespace KimberlingCoefficientGrowth

open OMA.S_oeis_a289245

private theorem slope_bounds : 5 / 2 ≤ slope ∧ slope < 8 / 3 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg (5 : ℝ)
  dsimp [slope]
  constructor
  · by_contra! h
    nlinarith [mul_self_le_mul_self hp (show Real.sqrt 5 ≤ 2 by linarith)]
  · by_contra! h
    nlinarith [mul_self_le_mul_self (show (0 : ℝ) ≤ 7 / 3 by norm_num)
      (show 7 / 3 ≤ Real.sqrt 5 by linarith)]

private theorem small_weights : weight 0 = 1 ∧ weight 1 = 4 ∧ weight 2 = 6 := by
  obtain ⟨lo, hi⟩ := slope_bounds
  have h0 : ⌊slope⌋ = (2 : ℤ) := Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
  have h1 : ⌊2 * slope⌋ = (5 : ℤ) := Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
  have h2 : ⌊3 * slope⌋ = (7 : ℤ) := Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
  norm_num [weight, h0, h1, h2]

private noncomputable def gap (k : ℕ) : ℤ := weight (k + 1) - weight k

private theorem gap_bounds (k : ℕ) : 2 ≤ gap k ∧ gap k ≤ 3 := by
  obtain ⟨lo, hi⟩ := slope_bounds
  let x : ℝ := ((k : ℝ) + 1) * slope
  have hlow := Int.floor_mono (show x + ((2 : ℤ) : ℝ) ≤ x + slope by norm_num; linarith)
  have hhigh := Int.floor_mono (show x + slope ≤ x + ((3 : ℤ) : ℝ) by norm_num; linarith)
  rw [Int.floor_add_intCast] at hlow hhigh
  have eqn : (((k + 1 : ℕ) : ℝ) + 1) * slope = x + slope := by
    dsimp [x]
    push_cast
    ring
  unfold gap weight
  rw [eqn]
  change 2 ≤ (⌊x + slope⌋ - 1) - (⌊x⌋ - 1) ∧ (⌊x + slope⌋ - 1) - (⌊x⌋ - 1) ≤ 3
  omega

private theorem series_split (u : ℕ → ℤ) (k : ℕ) :
    alternatingSeries u k = PowerSeries.C (u k) - PowerSeries.X * alternatingSeries u (k + 1) := by
  ext n
  cases n with
  | zero =>
    simp [alternatingSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_mk]
  | succ n =>
    have idx : k + (n + 1) = k + 1 + n := by omega
    rw [map_sub, PowerSeries.coeff_C, if_neg n.succ_ne_zero, PowerSeries.coeff_succ_X_mul]
    simp [alternatingSeries, pow_succ, idx]

private noncomputable def tail (u : ℕ → ℤ) (k n : ℕ) : ℤ :=
  PowerSeries.coeff n (alternatingSeries u k * generating)

private theorem tail_zero (u : ℕ → ℤ) (k : ℕ) : tail u k 0 = u k * a 0 := by
  simp [tail, a, alternatingSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_mk]

private theorem tail_succ (u : ℕ → ℤ) (k n : ℕ) :
    tail u k (n + 1) = u k * a (n + 1) - tail u (k + 1) n := by
  unfold tail a
  rw [series_split u k, sub_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul]

private theorem tail_gap (k n : ℕ) : tail gap k n = tail weight (k + 1) n - tail weight k n := by
  have eqn : alternatingSeries gap k = alternatingSeries weight (k + 1) - alternatingSeries weight k := by
    ext j
    simp only [alternatingSeries, PowerSeries.coeff_mk, map_sub, gap]
    rw [show k + j + 1 = k + 1 + j by omega, mul_sub]
  simp only [tail, eqn, sub_mul, map_sub]

private theorem reciprocal (n : ℕ) : tail weight 0 n = if n = 0 then 1 else 0 := by
  have h0 : PowerSeries.constantCoeff (alternatingSeries weight 0) = (↑(1 : ℤˣ) : ℤ) := by
    simp [alternatingSeries, PowerSeries.constantCoeff_mk, small_weights.1]
  rw [tail, generating, PowerSeries.mul_invOfUnit _ _ h0, PowerSeries.coeff_one]

private theorem small_terms : a 0 = 1 ∧ a 1 = 4 ∧ a 2 = 10 := by
  obtain ⟨w0,w1,w2⟩ := small_weights
  have h0 := reciprocal 0
  have h1 := reciprocal 1
  have h2 := reciprocal 2
  simp [tail_succ, tail_zero, w0, w1, w2] at h0 h1 h2
  omega

private theorem recurrence (n : ℕ) :
    a (n + 3) = 3 * a (n + 2) - 2 * a (n + 1) + tail gap 2 n := by
  have combine := tail_gap 0 (n + 2)
  have eqn := tail_succ weight 0 (n + 2)
  have w0 := small_weights.1
  have g0 : gap 0 = 3 := by simp [gap, small_weights]
  have g1 : gap 1 = 2 := by simp [gap, small_weights]
  rw [tail_succ gap 0 (n + 1), tail_succ gap 1 n, g0, g1] at combine
  rw [reciprocal, if_neg (by omega)] at combine
  rw [reciprocal, if_neg (by omega), w0] at eqn
  simp only [Nat.add_assoc, Nat.reduceAdd, one_mul, sub_zero] at combine eqn
  omega

private theorem pair_nonneg (k p : ℕ) (hp : 0 ≤ a p) (hd : 2 * a p ≤ a (p + 1)) :
    0 ≤ gap k * a (p + 1) - gap (k + 1) * a p := by
  have h1 := mul_le_mul_of_nonneg_right (gap_bounds k).1 (show 0 ≤ a (p + 1) by omega)
  have h2 := mul_le_mul_of_nonneg_right (gap_bounds (k + 1)).2 hp
  omega

private theorem tail_nonneg (n k : ℕ)
    (hp : ∀ p ≤ n, 0 ≤ a p) (hd : ∀ p < n, 2 * a p ≤ a (p + 1)) :
    0 ≤ tail gap k n := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    rw [tail_zero]
    exact mul_nonneg (le_trans (by norm_num) (gap_bounds k).1) (hp 0 (by omega))
  | one =>
    rw [tail_succ, tail_zero]
    exact pair_nonneg k 0 (hp 0 (by omega)) (hd 0 (by omega))
  | more n ih _ =>
    rw [tail_succ, tail_succ]
    have pair := pair_nonneg k (n + 1) (hp _ (by omega)) (hd _ (by omega))
    have rem := ih (k + 1 + 1) (fun p h => hp p (by omega)) (fun p h => hd p (by omega))
    omega

/-- Every term is positive, and its successor is at least twice as large. -/
theorem positive_and_doubling (n : ℕ) : 0 < a n ∧ 2 * a n ≤ a (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [small_terms]
    | 1 => norm_num [small_terms]
    | n + 2 =>
      obtain ⟨pos, step⟩ := ih (n + 1) (by omega)
      have rem := tail_nonneg n 2
        (fun p hp => (ih p (by omega)).1.le) (fun p hp => (ih p (by omega)).2)
      have next := recurrence n
      simp only [Nat.add_assoc, Nat.reduceAdd] at step ⊢
      omega

/-- Kimberling's strict increase conjecture. -/
theorem strictly_increasing : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨hp, hd⟩ := positive_and_doubling n
  omega

end KimberlingCoefficientGrowth

theorem OMA.solution : type_of% @OMA.S_oeis_a289245.main :=
  KimberlingCoefficientGrowth.strictly_increasing
