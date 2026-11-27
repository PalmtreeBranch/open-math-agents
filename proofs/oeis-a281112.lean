import OMAStatements.S_oeis_a281112
import Mathlib

-- Proof by Herman Palmgren (@PalmtreeBranch), using Codex.
-- Sources: https://oeis.org/A281112 and https://mathoverflow.net/questions/259821/

/-! The proof locates a real zero of the signed Wythoff series in an exact rational interval.
After rescaling the inverse series at this zero, its successive differences decay geometrically.
All finite bounds used below are evaluated by the Lean kernel. -/

/-! Existence of a root of the signed lower Wythoff series in the rational
interval that certifies all 86 digits displayed by OEIS A281112. -/

namespace A281112Root

/-- The lower Wythoff sequence, including the initial value 1. -/
def W (n : ℕ) : ℕ := ((n + 1) + Nat.sqrt (5 * (n + 1)^2)) / 2

/-- The integer formed by the 86 displayed digits. -/
def K : ℕ := 16889241107691652066863596437198336089614626466166721916456635666408929438604845975694
def S : ℕ := 10^85

theorem weight_eq_floor (n : ℕ) :
    (W n : ℤ) = ⌊((n : ℝ)+1)*((1+Real.sqrt 5)/2)⌋ := by
  let m := n + 1
  have sqrt_eq : Real.sqrt ((5*m^2 : ℕ) : ℝ) = Real.sqrt 5 * (m : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  have eqn : ((n : ℝ)+1)*((1+Real.sqrt 5)/2) =
      (Real.sqrt ((5*m^2 : ℕ) : ℝ) + (m : ℝ)) / ((2 : ℕ) : ℝ) := by
    rw [sqrt_eq]
    dsimp [m]
    push_cast
    ring
  rw [eqn, Int.floor_div_natCast, Int.floor_add_natCast, Real.floor_real_sqrt_eq_nat_sqrt]
  change (((m + Nat.sqrt (5*m^2)) / 2 : ℕ) : ℤ) = _
  omega

theorem weight_le (n : ℕ) : (W n : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
  have hfloor := Int.floor_le (((n : ℝ)+1)*((1+Real.sqrt 5)/2))
  rw [← weight_eq_floor n] at hfloor
  push_cast at hfloor
  have hs : Real.sqrt 5 ≤ 3 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  exact hfloor.trans (mul_le_mul_of_nonneg_left (by linarith : (1+Real.sqrt 5)/2 ≤ 2)
    (by positivity) |>.trans_eq (by ring))

noncomputable def denominatorValue (t : ℝ) : ℝ := ∑' n : ℕ, (W n : ℝ)*(-t)^n

private theorem majorant_summable :
    Summable (fun n : ℕ => 2 * ((n : ℝ)+1) * (3/5 : ℝ)^n) := by
  have h₀ := summable_pow_mul_geometric_of_norm_lt_one 0 (r := (3/5 : ℝ)) (by norm_num)
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (3/5 : ℝ)) (by norm_num)
  refine ((h₁.add h₀).mul_left (2 : ℝ)).congr ?_
  intro n
  change 2 * ((n : ℝ)^1*(3/5 : ℝ)^n + (n : ℝ)^0*(3/5 : ℝ)^n) = _
  ring

private theorem term_bound (n : ℕ) (t : ℝ) (ht : 0≤t) (hmax : t≤3/5) :
    ‖(W n : ℝ)*(-t)^n‖ ≤ 2 * ((n : ℝ)+1) * (3/5 : ℝ)^n := by
  rw [norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg ht,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul (weight_le n) (pow_le_pow_left₀ ht hmax _) (pow_nonneg ht _) (by positivity)

theorem weighted_summable (t : ℝ) (ht : 0≤t) (hmax : t≤3/5) :
    Summable (fun n : ℕ => (W n : ℝ)*(-t)^n) :=
  majorant_summable.of_norm_bounded (fun n => term_bound n t ht hmax)

private theorem continuous_denominator :
    ContinuousOn denominatorValue (Set.Icc 0 (3/5 : ℝ)) :=
  continuousOn_tsum (fun _ => by fun_prop) majorant_summable
    (fun n t ht => term_bound n t ht.1 ht.2)

private theorem shifted_weight (n : ℕ) : (W (n+451) : ℝ) ≤ 1000*(4/3 : ℝ)^n := by
  have hn : 2 * ((n : ℝ) + 452) ≤ 1000*(4/3 : ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      push_cast
      rw [pow_succ]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h := weight_le (n+451)
  push_cast at h
  linarith

private theorem tail_estimate (t : ℝ) (ht : 0≤t) (hmax : t≤3/5) :
    |∑' n : ℕ, (W (n+451) : ℝ)*(-t)^(n+451)| ≤ 5000*(3/5 : ℝ)^451 := by
  have geo := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)
  have major := geo.mul_left (1000*(3/5 : ℝ)^451)
  have bound (n : ℕ) : ‖(W (n+451) : ℝ)*(-t)^(n+451)‖ ≤
      1000*(3/5 : ℝ)^451*(4/5 : ℝ)^n := by
    rw [norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg ht, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (1000*(4/3 : ℝ)^n) * (3/5 : ℝ)^(n+451) :=
        mul_le_mul (shifted_weight n) (pow_le_pow_left₀ ht hmax _) (pow_nonneg ht _) (by positivity)
      _ = 1000*(3/5 : ℝ)^451*(4/5 : ℝ)^n := by
        rw [pow_add, show (4/5 : ℝ) = (4/3)*(3/5) by norm_num, mul_pow]
        generalize (3/5 : ℝ)^451 = c
        ring
  have hsNorm : Summable (fun n : ℕ => ‖(W (n+451) : ℝ)*(-t)^(n+451)‖) :=
    major.of_nonneg_of_le (fun n => norm_nonneg _) bound
  change ‖∑' n : ℕ, (W (n+451) : ℝ)*(-t)^(n+451)‖ ≤ _
  calc
    _ ≤ ∑' n : ℕ, ‖(W (n+451) : ℝ)*(-t)^(n+451)‖ := norm_tsum_le_tsum_norm hsNorm
    _ ≤ ∑' n : ℕ, 1000*(3/5 : ℝ)^451*(4/5 : ℝ)^n := hsNorm.tsum_le_tsum bound major
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      generalize (3/5 : ℝ)^451 = c
      ring

/-- After n terms, the value is q^n times the finite sum at p/q. -/
private def scaled (p q : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => (q : ℤ) * (scaled p q n + (W n : ℤ) * (-(p : ℤ))^n)

private theorem scaled_spec (p q : ℕ) (hq : 0<q) (n : ℕ) :
    (scaled p q n : ℝ) = (q : ℝ)^n *
      ∑ j ∈ Finset.range n, (W j : ℝ)*(-((p : ℝ)/q))^j := by
  induction n with
  | zero => simp [scaled]
  | succ n ih =>
    rw [scaled, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ih, Finset.sum_range_succ, pow_succ]
    have pq : (q : ℝ)^n * (-((p : ℝ)/q))^n = (-(p:ℝ))^n := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [← pq]
    ring

set_option maxRecDepth 20000 in
private theorem positive_cert :
    (10^90 : ℤ)*scaled S (K+1) 451 > ((K+1 : ℕ) : ℤ)^451 := by decide +kernel

set_option maxRecDepth 20000 in
private theorem negative_cert :
    (10^90 : ℤ)*scaled S K 451 < -(K : ℤ)^451 := by decide +kernel

private theorem tail_small : 5000*(3/5 : ℝ)^451 < 1/10^90 := by
  rw [show (451 : ℕ) = 225+226 by decide, pow_add]
  norm_num

/-- A zero in an open interval narrow enough to fix 85 places of its reciprocal. -/
theorem root_exists :
    ∃ t : ℝ, (S:ℝ)/((K:ℝ)+1) < t ∧ t < (S:ℝ)/K ∧
      HasSum (fun n : ℕ => (W n : ℝ)*(-t)^n) 0 := by
  let l := (S : ℝ)/((K : ℝ)+1)
  let u := (S : ℝ)/(K : ℝ)
  have ends : 0<l ∧ l<u ∧ u<3/5 := by norm_num [l,u,K,S]
  have inI : Set.Icc l u ⊆ Set.Icc (0:ℝ) (3/5) := fun t ht =>
    ⟨le_trans ends.1.le ht.1, le_trans ht.2 ends.2.2.le⟩
  have bounds (x : ℝ) (hx : x ∈ Set.Icc l u) :
      |denominatorValue x - ∑ j ∈ Finset.range 451, (W j:ℝ)*(-x)^j| < 1/10^90 := by
    obtain ⟨hmin,hmax⟩ := inI hx
    have eqn := (weighted_summable _ hmin hmax).sum_add_tsum_nat_add 451
    rw [denominatorValue, ← eqn, add_sub_cancel_left]
    exact (tail_estimate x hmin hmax).trans_lt tail_small
  have ql : 0 < (((K+1 : ℕ) : ℝ)^451) := by positivity
  have qu : 0 < ((K : ℝ)^451) := pow_pos (by norm_num [K]) _
  have positive : 0 < denominatorValue l := by
    have cert : (10:ℝ)^90 * (scaled S (K+1) 451 : ℝ) > (((K+1 : ℕ) : ℝ)^451) := by
      exact_mod_cast positive_cert
    rw [scaled_spec S (K+1) (by omega)] at cert
    have hpart : 1/(10:ℝ)^90 < ∑ j ∈ Finset.range 451, (W j:ℝ)*(-l)^j := by
      apply (div_lt_iff₀ (by positivity : 0 < (10:ℝ)^90)).mpr
      apply (mul_lt_mul_iff_right₀ ql).mp
      simpa only [Nat.cast_add, Nat.cast_one, l, mul_left_comm, mul_comm, mul_assoc, mul_one, one_mul] using cert
    have control := abs_lt.mp (bounds l ⟨le_rfl,ends.2.1.le⟩)
    linarith
  have negative : denominatorValue u < 0 := by
    have cert : (10:ℝ)^90 * (scaled S K 451 : ℝ) < -(K : ℝ)^451 := by
      exact_mod_cast negative_cert
    rw [scaled_spec S K (by decide)] at cert
    have hpart : (∑ j ∈ Finset.range 451, (W j:ℝ)*(-u)^j) < -(1/(10:ℝ)^90) := by
      conv_rhs => rw [← neg_div]
      apply (lt_div_iff₀ (by positivity : 0 < (10:ℝ)^90)).mpr
      apply (mul_lt_mul_iff_right₀ qu).mp
      simpa only [u, mul_left_comm, mul_comm, mul_assoc, mul_neg_one, neg_one_mul] using cert
    have control := abs_lt.mp (bounds u ⟨ends.2.1.le,le_rfl⟩)
    linarith
  obtain ⟨t, ht, hz⟩ := intermediate_value_Ioo' ends.2.1.le (continuous_denominator.mono inI)
    (show 0 ∈ Set.Ioo (denominatorValue u) (denominatorValue l) from ⟨negative,positive⟩)
  obtain ⟨hm,hM⟩ := inI (Set.Ioo_subset_Icc_self ht)
  exact ⟨t, ht.1, ht.2, hz ▸ (weighted_summable t hm hM).hasSum⟩

end A281112Root

open Filter Topology

namespace RatioTail

/-- The partial sum including the term of degree `n`. -/
def partialSum (w : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), w j * (-t) ^ j

theorem term_bound (w : ℕ → ℝ) (t : ℝ) (hw0 : ∀ j, 0 ≤ w j)
    (hw : ∀ j, w j ≤ 2 * ((j : ℝ) + 1)) (ht0 : 0 ≤ t) (ht : t ≤ 3 / 5) (j : ℕ) :
    |w j * (-t) ^ j| ≤ 12 * (7 / 10 : ℝ) ^ j := by
  have hBern := one_add_mul_le_pow (a := (1 / 6 : ℝ)) (by norm_num) j
  norm_num at hBern
  have hlin : w j ≤ 12 * (7 / 6 : ℝ) ^ j := by linarith [hw j]
  rw [abs_mul, abs_of_nonneg (hw0 j), abs_pow, abs_neg, abs_of_nonneg ht0]
  calc
    w j * t ^ j ≤ (12 * (7 / 6 : ℝ) ^ j) * (3 / 5 : ℝ) ^ j :=
      mul_le_mul hlin (pow_le_pow_left₀ ht0 ht _) (pow_nonneg ht0 _) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num

theorem partial_bound (w : ℕ → ℝ) (t : ℝ) (hw0 : ∀ j, 0 ≤ w j)
    (hw : ∀ j, w j ≤ 2 * ((j : ℝ) + 1)) (ht0 : 0 ≤ t) (ht : t ≤ 3 / 5)
    (hsum : HasSum (fun j => w j * (-t) ^ j) 0) (n : ℕ) :
    |partialSum w t n| ≤ 40 * (7 / 10 : ℝ) ^ (n + 1) := by
  have htend := (hsum.tendsto_sum_nat.sub_const (partialSum w t n)).abs
  have hbound : ∀ᶠ m : ℕ in atTop,
      |(∑ j ∈ Finset.range m, w j * (-t) ^ j) - partialSum w t n| ≤
        40 * (7 / 10 : ℝ) ^ (n + 1) := by
    filter_upwards [eventually_ge_atTop (n + 1)] with m hm
    rw [partialSum, ← Finset.sum_Ico_eq_sub (fun j => w j * (-t) ^ j) hm]
    calc
      _ ≤ ∑ j ∈ Finset.Ico (n + 1) m, |w j * (-t) ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico (n + 1) m, 12 * (7 / 10 : ℝ) ^ j :=
        Finset.sum_le_sum (fun j _ => term_bound w t hw0 hw ht0 ht j)
      _ = 12 * ∑ j ∈ Finset.Ico (n + 1) m, (7 / 10 : ℝ) ^ j := (Finset.mul_sum ..).symm
      _ ≤ 12 * ((7 / 10 : ℝ) ^ (n + 1) / (1 - 7 / 10)) := by
        exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num))
          (by norm_num)
      _ = _ := by ring
  simpa only [zero_sub, abs_neg] using le_of_tendsto htend hbound

theorem weighted_tail (w h : ℕ → ℝ) (t : ℝ) (hw0 : ∀ j, 0 ≤ w j)
    (hw : ∀ j, w j ≤ 2 * ((j : ℝ) + 1)) (ht0 : 0 ≤ t) (ht : t ≤ 3 / 5)
    (hsum : HasSum (fun j => w j * (-t) ^ j) 0)
    (hh : ∀ n, h (n + 1) = partialSum w t (n + 1) + (3 / 4) * partialSum w t n)
    (n : ℕ) : (∑ j ∈ Finset.Icc 32 n, |h j| * (10 / 9 : ℝ) ^ j) ≤ 1 / 5 := by
  have hq := partial_bound w t hw0 hw ht0 ht hsum
  have he (i : ℕ) : |h (i + 1)| ≤ 58 * (7 / 10 : ℝ) ^ (i + 1) := by
    rw [hh]
    calc
      _ ≤ |partialSum w t (i + 1)| + (3 / 4 : ℝ) * |partialSum w t i| := by
        simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)] using
          abs_add_le (partialSum w t (i + 1)) ((3 / 4) * partialSum w t i)
      _ ≤ 40 * (7 / 10 : ℝ) ^ ((i + 1) + 1) + (3 / 4) * (40 * (7 / 10 : ℝ) ^ (i + 1)) :=
        add_le_add (hq _) (mul_le_mul_of_nonneg_left (hq _) (by norm_num))
      _ = _ := by rw [pow_succ _ (i + 1)]; ring
  calc
    _ ≤ ∑ j ∈ Finset.Icc 32 n, 58 * (7 / 9 : ℝ) ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hj32, _⟩ := Finset.mem_Icc.mp hj
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      calc
        _ ≤ (58 * (7 / 10 : ℝ) ^ (i + 1)) * (10 / 9 : ℝ) ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (he i) (by positivity)
        _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num
    _ = 58 * ∑ j ∈ Finset.Ico 32 (n + 1), (7 / 9 : ℝ) ^ j := by
      have hi : Finset.Icc 32 n = Finset.Ico 32 (n + 1) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
      rw [Finset.mul_sum, hi]
    _ ≤ 58 * ((7 / 9 : ℝ) ^ 32 / (1 - 7 / 9)) := by
      exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num))
        (by norm_num)
    _ ≤ _ := by norm_num

end RatioTail

namespace RatioTail

theorem bound_total_from_head_tail (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hhead : (∑ j ∈ Finset.Icc 1 31, f j) ≤ 4 / 5)
    (htail : ∀ n, (∑ j ∈ Finset.Icc 32 n, f j) ≤ 1 / 5) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, f j) ≤ 1 := by
  have hdis : Disjoint (Finset.Icc 1 31) (Finset.Icc 32 n) := by
    simp only [Finset.disjoint_left, Finset.mem_Icc]
    omega
  have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 31 ∪ Finset.Icc 32 n := by
    intro j hj
    simp only [Finset.mem_union, Finset.mem_Icc] at *
    omega
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 31 ∪ Finset.Icc 32 n, f j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hf j)
    _ = _ := Finset.sum_union hdis
    _ ≤ 4 / 5 + 1 / 5 := add_le_add hhead (htail n)
    _ = 1 := by norm_num

end RatioTail

namespace RatioFinite

def W (n : ℕ) : ℕ := ((n + 1) + Nat.sqrt (5 * (n + 1)^2)) / 2

def q (t : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), (W i : ℝ) * (-t)^i

noncomputable def coefficient (t : ℝ) (j : ℕ) : ℝ := q t j + (3 / 4 : ℝ) * q t (j - 1)

def left : ℚ := 5920929 / 10000000

def right : ℚ := 5920930 / 10000000

def lowPower (i : ℕ) : ℚ := if Even i then left^i else -right^i

def highPower (i : ℕ) : ℚ := if Even i then right^i else -left^i

def lowSum (n : ℕ) : ℚ := ∑ i ∈ Finset.range (n + 1), (W i : ℚ) * lowPower i

def highSum (n : ℕ) : ℚ := ∑ i ∈ Finset.range (n + 1), (W i : ℚ) * highPower i

def bound (j : ℕ) : ℚ := max (-(lowSum j + (3 / 4 : ℚ) * lowSum (j - 1)))
    (highSum j + (3 / 4 : ℚ) * highSum (j - 1))

theorem power_bounds {t : ℝ} (htl : (left : ℝ) ≤ t) (htr : t ≤ (right : ℝ)) (i : ℕ) :
    (lowPower i : ℝ) ≤ (-t)^i ∧ (-t)^i ≤ (highPower i : ℝ) := by
  have hl : (0 : ℝ) ≤ (left : ℝ) := by norm_num [left]
  have l := pow_le_pow_left₀ hl htl i
  have u := pow_le_pow_left₀ (hl.trans htl) htr i
  rcases i.even_or_odd with he | ho
  · simpa [lowPower, highPower, he, he.neg_pow] using And.intro l u
  · simpa [lowPower, highPower, Nat.not_even_iff_odd.mpr ho, ho.neg_pow] using
      And.intro (neg_le_neg u) (neg_le_neg l)

theorem partial_bounds {t : ℝ} (htl : (left : ℝ) ≤ t) (htr : t ≤ (right : ℝ)) (n : ℕ) :
    (lowSum n : ℝ) ≤ q t n ∧ q t n ≤ (highSum n : ℝ) := by
  unfold lowSum highSum q
  push_cast
  constructor
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (power_bounds htl htr i).1 (Nat.cast_nonneg (W i))
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (power_bounds htl htr i).2 (Nat.cast_nonneg (W i))

theorem coefficient_bound {t : ℝ} (htl : (left : ℝ) ≤ t) (htr : t ≤ (right : ℝ)) (j : ℕ) :
    |coefficient t j| ≤ (bound j : ℝ) := by
  have hj := partial_bounds htl htr j
  have hprev := partial_bounds htl htr (j - 1)
  unfold bound coefficient
  push_cast
  apply abs_le.mpr
  constructor
  · apply le_trans (neg_le_neg (le_max_left _ _))
    linarith
  · apply le_trans _ (le_max_right _ _)
    linarith

set_option maxRecDepth 30000 in
theorem rational_bound :
    (∑ j ∈ Finset.Icc 1 31, bound j * (10 / 9 : ℚ)^j) < 4 / 5 := by decide +kernel

theorem finite_weight_bound {t : ℝ}
    (htl : (5920929 / 10000000 : ℝ) ≤ t) (htr : t ≤ (5920930 / 10000000 : ℝ)) :
    (∑ j ∈ Finset.Icc 1 31, |coefficient t j| * (10 / 9 : ℝ)^j) < 4 / 5 := by
  have l : (left : ℝ) ≤ t := by simpa [left] using htl
  have u : t ≤ (right : ℝ) := by simpa [right] using htr
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 31, (bound j : ℝ) * (10 / 9 : ℝ)^j := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (coefficient_bound l u j) (by positivity)
    _ < _ := by
      have hc : (((∑ j ∈ Finset.Icc 1 31, bound j * (10 / 9 : ℚ)^j) : ℚ) : ℝ) < ((4 / 5 : ℚ) : ℝ) :=
        Rat.cast_lt.mpr rational_bound
      push_cast at hc
      exact hc

def anchorTable (n : ℕ) : ℤ := [1, 3, 5, 9, 17, 30, 52, 90, 154, 262,
  446, 758, 1285, 2176, 3683, 6230, 10533, 17803, 30085, 50831,
  85873, 145063, 245037, 413891, 699082, 1180761, 1994293, 3368302,
  5688920, 9608292, 16227841, 27407792, 46289925, 78180465, 132041227,
  223008043, 376644184, 636124075, 1074366052, 1814523657, 3064593877].getD n 0

set_option maxRecDepth 30000 in
theorem anchor_table_recurrence : ∀ n : Fin 41, 1 ≤ n.val →
    anchorTable n.val = -∑ i ∈ Finset.Icc 1 n.val,
      (W i : ℤ) * (-1 : ℤ)^i * anchorTable (n.val - i) := by decide +kernel

theorem coefficient_at_forty {a : ℕ → ℝ} (ha0 : a 0 = 1)
    (hrec : ∀ n ≥ 1, a n = -∑ i ∈ Finset.Icc 1 n,
      (W i : ℝ) * (-1 : ℝ)^i * a (n - i)) : a 40 = 3064593877 := by
  have htable (n : ℕ) (hn : n ≤ 40) : a n = (anchorTable n : ℝ) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hzero : n = 0
      · rw [hzero, ha0]
        norm_num [anchorTable, List.getD]
      have hpos : 1 ≤ n := by omega
      have hcast : (anchorTable n : ℝ) = -∑ i ∈ Finset.Icc 1 n,
          (W i : ℝ) * (-1 : ℝ)^i * (anchorTable (n - i) : ℝ) := by
        have hc := congrArg (fun z : ℤ => (z : ℝ))
          (anchor_table_recurrence ⟨n, by omega⟩ hpos)
        push_cast at hc
        exact hc
      rw [hrec n hpos, hcast]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := (Finset.mem_Icc.mp hi).1
      rw [ih _ (by omega : n - i < n) (by omega)]
  have h40 : anchorTable 40 = 3064593877 := by decide +kernel
  rw [htable 40 (by decide), h40]
  norm_num

theorem normalized_anchor {a : ℕ → ℝ} {t : ℝ} (ha0 : a 0 = 1)
    (hrec : ∀ n ≥ 1, a n = -∑ i ∈ Finset.Icc 1 n,
      (W i : ℝ) * (-1 : ℝ)^i * a (n - i))
    (htl : (5920929 / 10000000 : ℝ) ≤ t) : 1 ≤ a 40 * t^40 := by
  rw [coefficient_at_forty ha0 hrec]
  calc
    1 ≤ 3064593877 * (5920929 / 10000000 : ℝ)^40 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) htl 40) (by norm_num)

end RatioFinite

open Filter Topology

namespace RatioStability

theorem geometric_decay (v h : ℕ → ℝ)
    (hv0 : |v 0| ≤ 2) (hv1 : |v 1| ≤ 2 * (9 / 10 : ℝ))
    (hrec : ∀ n ≥ 2, v n = -∑ j ∈ Finset.Icc 1 n, h j * v (n - j))
    (hweight : ∀ n, (∑ j ∈ Finset.Icc 1 n, |h j| * (10 / 9 : ℝ) ^ j) ≤ 1) :
    ∀ n, |v n| ≤ 2 * (9 / 10 : ℝ) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · simpa [hn0] using hv0
    by_cases hn1 : n = 1
    · simpa [hn1] using hv1
    have hn : 2 ≤ n := by omega
    rw [hrec n hn, abs_neg]
    calc
      |∑ j ∈ Finset.Icc 1 n, h j * v (n - j)|
          ≤ ∑ j ∈ Finset.Icc 1 n, |h j * v (n - j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 n, (2 * (9 / 10 : ℝ) ^ n) * (|h j| * (10 / 9 : ℝ) ^ j) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hj
        have hsub : n - j < n := by omega
        have hpow : (9 / 10 : ℝ) ^ (n - j) = (9 / 10 : ℝ) ^ n * (10 / 9 : ℝ) ^ j := by
          rw [pow_sub₀ _ (by norm_num : (9 / 10 : ℝ) ≠ 0) hle, ← inv_pow]
          norm_num
        rw [abs_mul]
        calc
          |h j| * |v (n - j)| ≤ |h j| * (2 * (9 / 10 : ℝ) ^ (n - j)) :=
            mul_le_mul_of_nonneg_left (ih _ hsub) (abs_nonneg _)
          _ = _ := by rw [hpow]; ring
      _ ≤ 2 * (9 / 10 : ℝ) ^ n := by
        rw [← Finset.mul_sum]
        simpa using mul_le_mul_of_nonneg_left (hweight n) (by positivity : 0 ≤ 2 * (9 / 10 : ℝ) ^ n)

theorem positive_limit_of_geometric_increments (b v : ℕ → ℝ)
    (hdiff : ∀ n, v (n + 1) = b (n + 1) - b n)
    (hdecay : ∀ n, |v n| ≤ 2 * (9 / 10 : ℝ) ^ n)
    (h40 : 1 ≤ b 40) :
    ∃ B : ℝ, 0 < B ∧ Tendsto b atTop (𝓝 B) ∧
      Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 1) := by
  have hdist (n : ℕ) : dist (b n) (b (n + 1)) ≤ (2 * (9 / 10 : ℝ)) * (9 / 10 : ℝ) ^ n := by
    rw [dist_comm, Real.dist_eq, ← hdiff]
    calc
      |v (n + 1)| ≤ 2 * (9 / 10 : ℝ) ^ (n + 1) := hdecay _
      _ = _ := by rw [pow_succ]; ring
  have hratio : (9 / 10 : ℝ) < 1 := by norm_num
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ hratio hdist)
  have htail := dist_le_of_le_geometric_of_tendsto _ _ hratio hdist hB 40
  have hsmall : (2 * (9 / 10 : ℝ)) * (9 / 10 : ℝ) ^ 40 / (1 - 9 / 10) < 1 := by norm_num
  rw [Real.dist_eq] at htail
  have hpos : 0 < B := by linarith [le_abs_self (b 40 - B)]
  refine ⟨B, hpos, hB, ?_⟩
  have hshift : Tendsto (fun n => b (n + 1)) atTop (𝓝 B) :=
    hB.comp (tendsto_add_atTop_nat 1)
  have hquot : Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 (B / B)) :=
    hshift.div hB hpos.ne'
  simpa only [div_self hpos.ne'] using hquot

theorem stability (b v h : ℕ → ℝ)
    (hb0 : b 0 = 1) (hv0 : v 0 = b 0)
    (hdiff : ∀ n, v (n + 1) = b (n + 1) - b n)
    (hv1 : |v 1| ≤ 2 * (9 / 10 : ℝ))
    (hrec : ∀ n ≥ 2, v n = -∑ j ∈ Finset.Icc 1 n, h j * v (n - j))
    (hweight : ∀ n, (∑ j ∈ Finset.Icc 1 n, |h j| * (10 / 9 : ℝ) ^ j) ≤ 1)
    (h40 : 1 ≤ b 40) :
    ∃ B : ℝ, 0 < B ∧ Tendsto b atTop (𝓝 B) ∧
      Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 1) := by
  have hbase : |v 0| ≤ 2 := by rw [hv0, hb0]; norm_num
  exact positive_limit_of_geometric_increments b v hdiff
    (geometric_decay v h hbase hv1 hrec hweight) h40

end RatioStability

namespace RatioBridge
open PowerSeries Finset Filter Topology

noncomputable def D (w : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => w n * (-1)^n

noncomputable def a (w : ℕ → ℝ) (n : ℕ) : ℝ := coeff n (D w)⁻¹

noncomputable def B (w : ℕ → ℝ) (t : ℝ) : PowerSeries ℝ := rescale t (D w)⁻¹
noncomputable def Q (w : ℕ → ℝ) (t : ℝ) : PowerSeries ℝ :=
  (1 - X)⁻¹ * rescale t (D w)
noncomputable def H (w : ℕ → ℝ) (t : ℝ) : PowerSeries ℝ :=
  (1 + C (3 / 4 : ℝ) * X) * Q w t
noncomputable def V (w : ℕ → ℝ) (t : ℝ) : PowerSeries ℝ := (1-X) * B w t

private theorem unit_geom : (1-X : PowerSeries ℝ) * (1-X)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp

private theorem unit_D (w : ℕ → ℝ) (hw : w 0 = 1) : D w * (D w)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp [D, hw]

theorem b_value (w : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    coeff n (B w t) = t^n * a w n := by simp [B,a]

private theorem q_eq (w : ℕ → ℝ) (t : ℝ) : (1-X) * Q w t = rescale t (D w) := by
  rw [Q, ← mul_assoc, unit_geom, one_mul]

theorem coeff_Q (w : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    coeff n (Q w t) = ∑ i ∈ range (n+1), w i * (-t)^i := by
  induction n with
  | zero =>
    have e := congrArg (coeff (R := ℝ) 0) (q_eq w t)
    simpa [sub_mul, D] using e
  | succ n ih =>
    have e := congrArg (coeff (R := ℝ) (n+1)) (q_eq w t)
    rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_rescale, D, coeff_mk] at e
    rw [sum_range_succ, ← ih]
    have p : (-t)^(n+1) = t^(n+1)*(-1)^(n+1) := by rw [← mul_pow]; ring
    rw [p]; linarith [mul_comm (w (n+1)) ((-1:ℝ)^(n+1))]

theorem coeff_H_succ (w : ℕ → ℝ) (t : ℝ) (n : ℕ) : coeff (n+1) (H w t) =
    coeff (n+1) (Q w t) + 3/4 * coeff n (Q w t) := by
  rw [H, add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul]

theorem coeff_H_zero (w : ℕ → ℝ) (t : ℝ) (hw : w 0 = 1) : coeff 0 (H w t) = 1 := by
  simp only [H, add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_zero_X_mul, mul_zero, add_zero]
  rw [coeff_Q]; simp [hw]

theorem coeff_B_zero (w : ℕ → ℝ) (t : ℝ) (hw : w 0 = 1) : coeff 0 (B w t) = 1 := by
  simp [B, constantCoeff_inv, D, hw]

theorem coeff_V_zero (w : ℕ → ℝ) (t : ℝ) : coeff 0 (V w t) = coeff 0 (B w t) := by
  simp [V, sub_mul]

theorem coeff_V_succ (w : ℕ → ℝ) (t : ℝ) (n : ℕ) : coeff (n+1) (V w t) =
    coeff (n+1) (B w t) - coeff n (B w t) := by
  rw [V, sub_mul, one_mul, map_sub, coeff_succ_X_mul]

private theorem hv_product (w : ℕ → ℝ) (t : ℝ) (hw : w 0 = 1) :
    H w t * V w t = 1 + C (3/4 : ℝ) * X := by
  calc
    H w t * V w t = (1+C (3/4 : ℝ)*X) * ((1-X)*(1-X)⁻¹) *
      (rescale t (D w) * rescale t (D w)⁻¹) := by unfold H V B Q; ring
    _ = _ := by rw [unit_geom, ←map_mul, unit_D w hw, map_one]; ring

theorem recurrence (w : ℕ → ℝ) (t : ℝ) (hw : w 0 = 1) (n : ℕ) (hn : 2 ≤ n) :
    coeff n (V w t) = -∑ j ∈ Icc 1 n, coeff j (H w t) * coeff (n-j) (V w t) := by
  have e := congrArg (coeff (R := ℝ) n) (hv_product w t hw)
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have split : range (n+1) = insert 0 (Icc 1 n) := by ext j; simp; omega
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, split,
    sum_insert (by simp), map_add, coeff_one, coeff_C_mul, coeff_X] at e
  simp [h0, h1, coeff_H_zero w t hw] at e
  linarith

theorem a_recurrence (w : ℕ → ℝ) (hw : w 0 = 1) (n : ℕ) (hn : 1 ≤ n) :
    a w n = -∑ j ∈ Icc 1 n, w j * (-1)^j * a w (n-j) := by
  have e := congrArg (coeff (R := ℝ) n) (unit_D w hw)
  have split : range (n+1) = insert 0 (Icc 1 n) := by ext j; simp; omega
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, split,
    sum_insert (by simp), coeff_one, if_neg (by omega)] at e
  simpa [a, D, coeff_mk, hw, eq_neg_iff_add_eq_zero] using e

theorem small_difference (w : ℕ → ℝ) (hw : w 0 = 1) (hw1 : w 1 = 3) (t : ℝ)
    (hl : (1/2 : ℝ) ≤ t) (hu : t ≤ 3/5) : |coeff 1 (V w t)| ≤ 2*(9/10:ℝ) := by
  have z : a w 0 = 1 := by simpa [b_value] using coeff_B_zero w t hw
  have o := a_recurrence w hw 1 (by decide)
  simp [hw1, z] at o
  rw [coeff_V_succ w t 0, b_value, b_value]
  simp [o,z]
  rw [abs_le]; constructor <;> linarith

theorem ratio_unscale (w : ℕ → ℝ) (t : ℝ) (ht : 0 < t)
    (lim : Tendsto (fun n => coeff (n+1) (B w t) / coeff n (B w t)) atTop (𝓝 1)) :
    Tendsto (fun n => a w (n+1) / a w n) atTop (𝓝 (1/t)) := by
  have ident (n : ℕ) : (coeff (n+1) (B w t) / coeff n (B w t)) / t =
      a w (n+1) / a w n := by
    rw [b_value, b_value, pow_succ]
    by_cases hz : a w n = 0
    · simp [hz]
    · field_simp [ne_of_gt ht, hz]
  exact (lim.div_const t).congr (fun n => ident n)

end RatioBridge

namespace KimberlingRatioLimit
open Filter Topology PowerSeries Finset RatioBridge

private abbrev w (n : ℕ) : ℝ := A281112Root.W n

private theorem agree : OMA.S_oeis_a281112.weight = w := by
  funext n
  unfold OMA.S_oeis_a281112.weight w
  rw [← A281112Root.weight_eq_floor]
  norm_cast

private theorem weight_norm (t : ℝ) (hl : 5920929/10000000 ≤ t)
    (hu : t ≤ 5920930/10000000) (hs : HasSum (fun n => w n * (-t)^n) 0) (n : ℕ) :
    (∑ j ∈ Icc 1 n, |coeff j (H w t)| * (10/9 : ℝ)^j) ≤ 1 := by
  have hsuc (k : ℕ) : coeff (k+1) (H w t) =
      RatioTail.partialSum w t (k+1) + (3/4)*RatioTail.partialSum w t k := by
    rw [coeff_H_succ, coeff_Q, coeff_Q]; rfl
  have eqc (k : ℕ) (hk : 1 ≤ k) : coeff k (H w t) = RatioFinite.coefficient t k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact hsuc j
  have head : (∑ j ∈ Icc 1 31, |coeff j (H w t)| * (10/9 : ℝ)^j) ≤ 4/5 := by
    calc
      _ = ∑ j ∈ Icc 1 31, |RatioFinite.coefficient t j| * (10/9 : ℝ)^j := by
        apply sum_congr rfl
        intro j hj
        rw [eqc j (mem_Icc.mp hj).1]
      _ ≤ _ := (RatioFinite.finite_weight_bound hl hu).le
  have tpos : 0 ≤ t := by linarith
  have tbound : t ≤ 3/5 := by linarith
  exact RatioTail.bound_total_from_head_tail _ (fun _ => by positivity) head
    (RatioTail.weighted_tail w _ t (fun _ => Nat.cast_nonneg _) A281112Root.weight_le
      tpos tbound hs hsuc) n

private theorem value : ∃ L : ℝ,
    Tendsto (fun n : ℕ => RatioBridge.a w (n+1) / RatioBridge.a w n) atTop (𝓝 L) ∧
    (A281112Root.K : ℝ)/A281112Root.S ≤ L ∧ L < ((A281112Root.K : ℝ)+1)/A281112Root.S := by
  obtain ⟨t, hl, hu, hs⟩ := A281112Root.root_exists
  have left : (5920929/10000000 : ℝ) ≤ t := le_trans (by norm_num [A281112Root.S,A281112Root.K]) hl.le
  have right : t ≤ (5920930/10000000 : ℝ) := le_trans hu.le (by norm_num [A281112Root.S,A281112Root.K])
  have tpos : 0 < t := by linarith
  have w0 : w 0 = 1 := by norm_num [w,A281112Root.W]
  have w1 : w 1 = 3 := by norm_num [w,A281112Root.W]
  have b0 := coeff_B_zero w t w0
  have a0 : RatioBridge.a w 0 = 1 := by simpa [b_value] using b0
  have anchor : 1 ≤ coeff 40 (B w t) := by
    rw [b_value, mul_comm]
    exact RatioFinite.normalized_anchor a0 (a_recurrence w w0) left
  obtain ⟨_,_,_,ratio⟩ := RatioStability.stability
    (fun j => coeff j (B w t)) (fun j => coeff j (V w t)) (fun j => coeff j (H w t))
    b0 (coeff_V_zero w t) (coeff_V_succ w t)
    (small_difference w w0 w1 t (by linarith) (by linarith))
    (recurrence w t w0) (weight_norm t left right hs) anchor
  refine ⟨1/t, ratio_unscale w t tpos ratio, ?_, ?_⟩
  have ks : (0 : ℝ) < A281112Root.K := by norm_num [A281112Root.K]
  have ss : (0 : ℝ) < A281112Root.S := by norm_num [A281112Root.S]
  · apply (div_le_div_iff₀ ss tpos).2
    have ha := (lt_div_iff₀ ks).1 hu
    linarith
  · apply (div_lt_div_iff₀ tpos (by norm_num [A281112Root.S])).2
    have ha := (div_lt_iff₀ (by positivity : 0 < (A281112Root.K : ℝ)+1)).1 hl
    linarith

end KimberlingRatioLimit

theorem OMA.solution : type_of% @OMA.S_oeis_a281112.main := by
  change ∃ L : ℝ, Filter.Tendsto (fun n : ℕ =>
    RatioBridge.a OMA.S_oeis_a281112.weight (n+1) / RatioBridge.a OMA.S_oeis_a281112.weight n)
    Filter.atTop (nhds L) ∧ _ ≤ L ∧ L < _
  rw [KimberlingRatioLimit.agree]
  have scale : (A281112Root.S : ℝ) = (10 : ℝ)^85 := by norm_num [A281112Root.S]
  rw [← scale]
  exact KimberlingRatioLimit.value
