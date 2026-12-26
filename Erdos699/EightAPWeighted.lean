module

public import Erdos699.EightAPForms

/-!
# Weighted bounds for the two half-integral parameters

The weights 2/5 and 7/3 apply to the ordinary binomial expansions
bounding the positive and negative half-integral parameters.
-/

@[expose] public section
noncomputable section

namespace Erdos699.Peaks.Eight.AP
open Finset Polynomial Erdos699.Seven.Four

private theorem coeff_weight {j n : ℕ} (hj : j ≤ n) {t : ℚ} (ht : 0 < t) :
    (n.choose j:ℚ) ≤ (1+t)^n * (1/t)^j := by
  rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos ht _),mul_comm,add_comm,add_pow]
  have h := single_le_sum (f:=fun i => t^i * 1^(n-i) * n.choose i)
    (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hj))
  simpa only [one_pow,mul_one] using h

private theorem upper_coeff {A m j : ℕ} (h : m ≤ A) (hj : j ≤ m) :
    |Ring.choose (half A) j| ≤ (7/5:ℚ)^(A+1) * (5/2)^m := by
  have hl : j ≤ A+1 := by omega
  refine (choose_half_le hl).trans ((coeff_weight hl (by norm_num : (0:ℚ) < 2/5)).trans ?_)
  rw [show (1+2/5:ℚ)=7/5 by norm_num,show (1/(2/5):ℚ)=5/2 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (by positivity)

private theorem lower_coeff {D k j : ℕ} (h : 1 ≤ D) (hj : j ≤ k) :
    |Ring.choose (-half D) j| ≤ (10/3:ℚ)^D * (10/7)^k := by
  have he : |Ring.choose (-half D) j| = |Ring.choose (half (D+j-1)) j| := by
    rcases neg_choice h j with eq | eq <;> simp only [eq,abs_neg]
  rw [he]
  refine (choose_half_le (by omega : j ≤ D+j-1+1)).trans ?_
  rw [show D+j-1+1=D+j by omega]
  refine (coeff_weight (by omega : j ≤ D+j) (by norm_num : (0:ℚ) < 7/3)).trans ?_
  rw [show (1+7/3:ℚ)=10/3 by norm_num,pow_add,mul_assoc,← mul_pow,
    show (10/3*(1/(7/3)):ℚ)=10/7 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (by positivity)

private theorem weight {i m : ℕ} (hi : i ≤ m) {Y : ℚ} (hY : 1 < Y) :
    (Y-1)^(m-i) ≤ Y^m * (1/Y)^i := by
  have hy : 0 < Y := by linarith
  calc
    _ ≤ Y^(m-i) := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = _ := by rw [one_div,inv_pow,pow_sub₀ Y hy.ne' hi]

private theorem eval_expand {a b : ℚ} {m N : ℕ}
    (he : a+b = (N:ℚ)) (hm : m ≤ N) (Y : ℚ) :
    (F a b m).eval ((Y-1)/4) =
      ∑ i ∈ range (m+1), Ring.choose a (m-i) * (Y-1)^(m-i) *
        ((N-(m-i)).choose i : ℚ) := by
  rw [F_formula,eval_finsetSum,← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have h : i ≤ m := by have := mem_range.mp hi; omega
  rw [show m+1-1-i=m-i by omega,eval_mul,eval_C,eval_pow,eval_X,he,
    ← Nat.cast_sub (by omega : m-i ≤ N),Ring.choose_natCast,
    show m-(m-i)=i by omega]
  conv_rhs => rw [show Y-1=4*((Y-1)/4) by ring,mul_pow]
  ring

private theorem eval_height {a b L Y : ℚ} {m N : ℕ}
    (he : a+b = (N:ℚ)) (hm : m ≤ N) (hl : 0 ≤ L) (hY : 1 < Y)
    (hc : ∀ j, j ≤ m → |Ring.choose a j| ≤ L) :
    |(F a b m).eval ((Y-1)/4)| ≤ L * Y^m * (1+1/Y)^N := by
  have h0 : 0 < Y := by linarith
  have h1 : 0 < Y-1 := by linarith
  rw [eval_expand he hm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (m+1), L * Y^m * ((1/Y)^i * N.choose i) := by
      refine sum_le_sum fun i hi => ?_
      have h : i ≤ m := by have := mem_range.mp hi; omega
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℚ) ≤ (Y-1)^(m-i)),
        abs_of_nonneg (by positivity : (0:ℚ) ≤ ((N-(m-i)).choose i : ℚ))]
      calc
        _ ≤ L * (Y^m * (1/Y)^i) * (N.choose i : ℚ) := by
          exact mul_le_mul (mul_le_mul (hc _ (Nat.sub_le ..)) (weight h hY) (by positivity) hl)
            (by exact_mod_cast Nat.choose_le_choose i (Nat.sub_le N (m-i))) (by positivity) (by positivity)
        _ = _ := by ring
    _ ≤ ∑ i ∈ range (N+1), L * Y^m * ((1/Y)^i * N.choose i) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
    _ = _ := by
      rw [← Finset.mul_sum,add_comm (1:ℚ),add_pow]
      simp

theorem positive_height {A D m k : ℕ} (he : A = m+k+D) {Y : ℚ} (hY : 1 < Y) :
    |(F (half A) (-half D) m).eval ((Y-1)/4)| ≤
      ((7/5:ℚ)^(A+1) * (5/2)^m) * Y^m * (1+1/Y)^(m+k) := by
  refine eval_height ?_ (by omega) (by positivity) hY (fun j hj => upper_coeff (by omega) hj)
  unfold half
  rw [he]
  push_cast
  ring

theorem negative_height {A D m k : ℕ} (hD : 1 ≤ D) (he : A = m+k+D)
    {Y : ℚ} (hY : 1 < Y) :
    |(F (-half D) (half A) k).eval ((Y-1)/4)| ≤
      ((10/3:ℚ)^D * (10/7)^k) * Y^k * (1+1/Y)^(m+k) := by
  refine eval_height ?_ (by omega) (by positivity) hY (fun j hj => lower_coeff hD hj)
  unfold half
  rw [he]
  push_cast
  ring

end Erdos699.Peaks.Eight.AP
