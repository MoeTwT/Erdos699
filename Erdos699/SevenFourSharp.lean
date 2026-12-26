module

public import Erdos699.SevenFourHeight

/-!
# Weighted height bound for the first four-point form

Use a single term of the binomial theorem with weights r and s.
The other half-integral exponent is summed using Pascal's identity.
-/

@[expose] public section
namespace Erdos699.Seven.Four
open Finset

private theorem weigh {A m j r s : ℕ} (hm : m ≤ A+1) (hj : j ≤ m) (hrs : r ≤ s) :
    (s : ℚ)^(A+1-m) * r^m * |Ring.choose (half A) j| ≤ ((s : ℚ) + r)^(A+1) := by
  have h1 : (s : ℚ)^(A+1-m) * r^m ≤ (r : ℚ)^j * s^(A+1-j) := by
    calc
      _ = (s : ℚ)^(A+1-m) * (r^j * (r : ℚ)^(m-j)) := by
        rw [← pow_add, Nat.add_sub_of_le hj]
      _ ≤ (s : ℚ)^(A+1-m) * (r^j * (s : ℚ)^(m-j)) := by gcongr
      _ = _ := by
        rw [mul_left_comm, ← pow_add, show A+1-m+(m-j) = A+1-j by omega]
  calc
    _ ≤ (r : ℚ)^j * s^(A+1-j) * (A+1).choose j :=
      mul_le_mul h1 (choose_half_le (hj.trans hm)) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [add_comm (s : ℚ), add_pow]
      exact single_le_sum (f:=fun i => (r : ℚ)^i * s^(A+1-i) * (A+1).choose i)
        (fun _ _ => by positivity) (mem_range.mpr (by omega : j < A+1+1))

private theorem geo_tail (m : ℕ) : ∑ i ∈ range m, (2 : ℚ)*(1/81)^(i+1) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    simp only [pow_succ _ (_+1), ← mul_assoc, ← sum_mul]
    linarith

private theorem partial_bound (B m : ℕ) :
    ∑ j ∈ range (m+1), |Ring.choose (half B) j| * (1/81 : ℚ)^j ≤ 2*(82/81)^B := by
  induction B with
  | zero =>
    rw [sum_range_succ', pow_zero]
    simp only [Ring.choose_zero_right, abs_one, pow_zero, mul_one]
    have h : ∑ i ∈ range m, |Ring.choose (half 0) (i+1)| * (1/81 : ℚ)^(i+1) ≤ 1 := by
      refine le_trans (sum_le_sum ?_) (geo_tail m)
      intro i _
      exact mul_le_mul_of_nonneg_right (by simpa using choose_half_bound 0 (i+1)) (by positivity)
    linarith
  | succ B ih =>
    let f (j : ℕ) := |Ring.choose (half B) j| * (1/81 : ℚ)^j
    have h0 : f 0 = 1 := by simp [f]
    have hle : ∑ j ∈ range m, f j ≤ 2*(82/81)^B :=
      le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ m))
        (fun i _ _ => by unfold f; positivity)) ih
    have hle' : (∑ j ∈ range m, f (j+1)) + 1 ≤ 2*(82/81)^B := by
      rw [← h0, ← sum_range_succ']
      exact ih
    rw [sum_range_succ']
    simp only [Ring.choose_zero_right, abs_one, pow_zero, mul_one]
    have hx : half (B+1) = half B + 1 := by unfold half; push_cast; ring
    calc
      _ ≤ (∑ j ∈ range m, (f j * (1/81) + f (j+1))) + 1 := by
        refine add_le_add_left ?_ _
        refine sum_le_sum fun j _ => ?_
        rw [hx, Ring.choose_succ_succ]
        refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans_eq ?_
        unfold f
        rw [pow_succ]
        ring
      _ ≤ _ := by rw [sum_add_distrib, ← sum_mul, pow_succ]; linarith

theorem P_sharp {A B m r s : ℕ} (hm : m ≤ A+1) (hrs : r ≤ s) :
    (s : ℚ)^(A+1-m) * r^m * |P A B m| ≤
      2 * (82/81)^B * ((s : ℚ)+r)^(A+1) * 81^m := by
  rw [P_eq (by omega : m ≤ A+B+1)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  let f (i : ℕ) := |Ring.choose (half B) i| * (1/81 : ℚ)^i
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ range (m+1), (((s : ℚ)+r)^(A+1) * 81^m) * f (m-j) := by
      refine sum_le_sum fun j hj => ?_
      have hjm := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ 81^j),
        ← mul_assoc, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (weigh hm hjm hrs) (by positivity)) (abs_nonneg _)).trans_eq ?_
      have hp : (81 : ℚ)^m = 81^j * 81^(m-j) := by rw [← pow_add, Nat.add_sub_of_le hjm]
      unfold f
      rw [hp, div_pow, one_pow]
      field_simp
    _ ≤ _ := by
      rw [← mul_sum]
      have hr : ∑ j ∈ range (m+1), f (m-j) = ∑ j ∈ range (m+1), f j := by
        simpa using sum_range_reflect f (m+1)
      rw [hr, mul_comm, ← mul_assoc]
      gcongr
      exact partial_bound _ _

theorem P_weighted {A B m r s : ℕ} (hm : m ≤ A+1) (hrs : r ≤ s) :
    (s : ℚ)^(A+1-m) * r^m * |P A B m| ≤
      2^(B+1) * ((s : ℚ)+r)^(A+1) * 81^m := by
  refine (P_sharp hm hrs).trans ?_
  rw [pow_succ' (2 : ℚ)]
  gcongr
  norm_num

end Erdos699.Seven.Four
