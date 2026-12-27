module

public import Erdos699.EightAPWeighted
public import Erdos699.SevenFourSharpQ
import all Erdos699.EightAPWeighted

/-!
# Bounds for the two forms with positive parameters

For the second form, keep the reciprocal binomial coefficient from
the tail of the half-integral binomial expansion.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.AP.Flip
open Finset Polynomial Erdos699.Seven.Four
set_option Elab.async false
set_option maxHeartbeats 1600000

theorem positive {A B m k : ℕ} {Y t : ℚ} (hA : A+B+1 = m+k) (hm : m ≤ A+1)
    (hY : 1 < Y) (ht : 0 < t) (ht' : t ≤ 1) :
    |(F (half A) (half B) m).eval ((Y-1)/4)| ≤
      (1+t)^(A+1) * (1/t)^m * Y^m * (1+1/Y)^(m+k) := by
  refine eval_height (by rw [half_sum,hA]) (Nat.le_add_right m k) (by positivity) hY ?_
  intro j hj
  have h := hj.trans hm
  have ht1 : 1 ≤ 1/t := (le_div_iff₀ ht).mpr (by simpa)
  refine (choose_half_le h).trans ((coeff_weight h ht).trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hj) (by positivity)

theorem tail {A B m k : ℕ} {Y : ℚ} (hA : A+B+1 = m+k) (hk : 6*(B+1) ≤ k)
    (hY : 1 < Y) :
    (k.choose (B+1) : ℚ) * |(F (half B) (half A) k).eval ((Y-1)/4)| ≤
      Y^k * (1+2/Y)^(m+k) := by
  have he : half B + half A = ((m+k:ℕ):ℚ) := by rw [add_comm,half_sum,hA]
  have h0 : 0 < Y := by linarith
  have h1 : 0 < Y-1 := by linarith
  rw [eval_expand he (Nat.le_add_left k m)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ range (k+1), Y^k * ((2/Y)^i * (m+k).choose i) := by
      refine sum_le_sum fun i hi => ?_
      have h : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℚ) ≤ (Y-1)^(k-i)),
        abs_of_nonneg (by positivity : (0:ℚ) ≤ ((m+k-(k-i)).choose i : ℚ)),
        ← mul_assoc, ← mul_assoc]
      refine (mul_le_mul (mul_le_mul (choose_drop hk h) (weight h hY) (by positivity)
        (by positivity)) (show ((m+k-(k-i)).choose i : ℚ) ≤ (m+k).choose i by
          exact_mod_cast Nat.choose_le_choose i (Nat.sub_le (m+k) (k-i)))
        (by positivity) (by positivity)).trans_eq ?_
      rw [show (2:ℚ)/Y=2*(1/Y) by ring, mul_pow]
      ring
    _ ≤ ∑ i ∈ range (m+k+1), Y^k * ((2/Y)^i * (m+k).choose i) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
    _ = _ := by
      rw [← Finset.mul_sum,add_comm (1:ℚ),add_pow]
      simp

end Erdos699.Peaks.Eight.AP.Flip
