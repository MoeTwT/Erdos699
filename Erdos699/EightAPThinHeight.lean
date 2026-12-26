module

public import Erdos699.EightAPWeighted
import all Erdos699.EightAPWeighted

/-!
# Refined height bounds for a small negative parameter

In the first evaluation, use the nested binomial identity before
summing over the coefficients. In the second, retain the exact
power of Y−1 and use a large weight for the negative parameter.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.AP
open Finset Polynomial Erdos699.Seven.Four

private theorem nested {A m k i : ℕ} (h : m+k ≤ A+1) (hi : i ≤ m) :
    |Ring.choose (half A) (m-i)| * ((m+k-(m-i)).choose i:ℚ) ≤
      ((A+1).choose m:ℚ) * m.choose i := by
  have hm : m-i ≤ m := Nat.sub_le _ _
  refine (mul_le_mul (choose_half_le (by omega : m-i ≤ A+1))
    (show ((m+k-(m-i)).choose i:ℚ) ≤ (A+1-(m-i)).choose i by
      exact_mod_cast Nat.choose_le_choose i (by omega : m+k-(m-i) ≤ A+1-(m-i)))
    (by positivity) (by positivity)).trans_eq ?_
  have ht := Nat.choose_mul (n:=A+1) hm
  rw [Nat.choose_symm hi, show m-(m-i)=i by omega] at ht
  exact_mod_cast ht.symm

theorem thin_positive {A D m k : ℕ} (he : A = m+k+D) {Y : ℚ} (hY : 1 < Y) :
    |(F (half A) (-half D) m).eval ((Y-1)/4)| ≤ (3/2:ℚ)^(A+1) * (2*Y)^m := by
  have hab : half A + -half D = ((m+k : ℕ):ℚ) := by unfold half; rw [he]; push_cast; ring
  have h0 : 0 < Y := by linarith
  have h1 : 0 < Y-1 := by linarith
  rw [eval_expand hab (Nat.le_add_right m k)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (m+1), ((A+1).choose m:ℚ) * ((Y-1)^(m-i) * m.choose i) := by
      refine sum_le_sum fun i hi => ?_
      have h : i ≤ m := by have := mem_range.mp hi; omega
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℚ) ≤ (Y-1)^(m-i)),
        abs_of_nonneg (by positivity : (0:ℚ) ≤ ((m+k-(m-i)).choose i : ℚ)),
        mul_right_comm, mul_comm ((Y-1)^(m-i)),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (nested (by omega) h) (by positivity)
    _ = ((A+1).choose m:ℚ) * Y^m := by
      rw [← Finset.mul_sum]
      conv_rhs => rw [show Y=1+(Y-1) by ring,add_pow]
      simp only [one_pow,one_mul]
    _ ≤ _ := by
      have ht := coeff_weight (by omega : m ≤ A+1) (by norm_num : (0:ℚ) < 1/2)
      rw [show (1+1/2:ℚ)=3/2 by norm_num,show (1/(1/2):ℚ)=2 by norm_num] at ht
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (by positivity)

private theorem small_neg {D k j : ℕ} {W : ℚ} (hW : 0 < W) (h : 1 ≤ D) (hj : j ≤ k) :
    |Ring.choose (-half D) j| ≤ (1+W)^D * ((1+W)/W)^k := by
  have he : |Ring.choose (-half D) j| = |Ring.choose (half (D+j-1)) j| := by
    rcases neg_choice h j with eq | eq <;> simp only [eq,abs_neg]
  rw [he]
  refine (choose_half_le (by omega : j ≤ D+j-1+1)).trans ?_
  rw [show D+j-1+1=D+j by omega]
  refine (coeff_weight (by omega : j ≤ D+j) hW).trans ?_
  rw [pow_add,mul_assoc,← mul_pow,show (1+W)*(1/W)=(1+W)/W by field_simp]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((le_div_iff₀ hW).mpr (by linarith)) hj) (by positivity)

theorem thin_negative {A D m k : ℕ} (hD : 1 ≤ D) (he : A = m+k+D)
    {W Y : ℚ} (hW : 0 < W) (hY : 1 < Y) :
    |(F (-half D) (half A) k).eval ((Y-1)/4)| ≤
      ((1+W)^D * ((1+W)/W)^k) * Y^k * (Y/(Y-1))^m := by
  have hab : -half D + half A = ((m+k : ℕ):ℚ) := by unfold half; rw [he]; push_cast; ring
  have h1 : 0 < Y-1 := by linarith
  let L : ℚ := (1+W)^D * ((1+W)/W)^k
  have hl : 0 ≤ L := by unfold L; positivity
  rw [eval_expand hab (Nat.le_add_left k m)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (k+1), L * (Y-1)^k * ((1/(Y-1))^i * (m+k).choose i) := by
      refine sum_le_sum fun i hi => ?_
      have h : i ≤ k := by have := mem_range.mp hi; omega
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℚ) ≤ (Y-1)^(k-i)),
        abs_of_nonneg (by positivity : (0:ℚ) ≤ ((m+k-(k-i)).choose i : ℚ)),
        pow_sub₀ _ h1.ne' h, one_div, inv_pow, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (small_neg hW hD (Nat.sub_le k i)) (by positivity)) (by positivity))
          (by exact_mod_cast Nat.choose_le_choose i (Nat.sub_le (m+k) (k-i))) (by positivity) (by positivity)
    _ ≤ ∑ i ∈ range (m+k+1), L * (Y-1)^k * ((1/(Y-1))^i * (m+k).choose i) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
    _ = L * (Y-1)^k * (1/(Y-1)+1)^(m+k) := by rw [← Finset.mul_sum,add_pow]; simp
    _ = _ := by
      rw [show 1/(Y-1)+1=Y/(Y-1) by field_simp; ring,pow_add,mul_comm ((Y/(Y-1))^m),
        ← mul_assoc, mul_assoc L,← mul_pow,show (Y-1)*(Y/(Y-1))=Y by field_simp]

end Erdos699.Peaks.Eight.AP
