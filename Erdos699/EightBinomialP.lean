module

public import Erdos699.EightBinomialHeight
import all Erdos699.EightAPWeighted

/-!
# A weighted binomial bound for the first arithmetic-progression form

In the translated expansion of this form, each ordinary binomial coefficient
of order N−i can be bounded before summing over the half-integral parameter.
This retains a factor of (X+V) to the power D in the denominator.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.AP.Interval.BinomialSharp
open Erdos699.Seven.Four Finset

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

private theorem one_coeff (k i : ℕ) {X V : ℚ} (hx : 0 < X) (hv : 0 < V) :
    ((k+i).choose i : ℚ) * X^i * V^k ≤ (X+V)^(k+i) := by
  rw [add_pow]
  have h := single_le_sum (f:=fun j => X^j * V^(k+i-j) * ((k+i).choose j : ℚ))
    (fun j _ => by positivity) (mem_range.mpr (by omega : i < k+i+1))
  rw [Nat.add_sub_cancel] at h
  exact (by ring : ((k+i).choose i : ℚ) * X^i * V^k =
    X^i * V^k * ((k+i).choose i : ℚ)).trans_le h

theorem estimate {A D m k : ℕ} (he : A = m+k+D) {Y X V : ℚ} (hY : 1 < Y)
    (hx : 0 < X) (hv : 0 < V) :
    |(F (half A) (-half D) m).eval ((Y-1)/4)| * (X^m * V^k * (X+V)^(D+1)) ≤
      (Y*X+V)^(A+1) := by
  have hab : half A + -half D = ((m+k : ℕ):ℚ) := by unfold half; rw [he]; push_cast; ring
  have hy : 0 < Y-1 := by linarith
  rw [eval_expand hab (Nat.le_add_right m k)]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ range (m+1), ((Y-1)*X)^(m-i) * (X+V)^(A+1-(m-i)) * ((A+1).choose (m-i) : ℚ) := by
      refine sum_le_sum fun i hi => ?_
      have h : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
      have hc := choose_half_le (A:=A) (by omega : m-i ≤ A+1)
      have ht := one_coeff k i hx hv
      rw [show m+k-(m-i)=k+i by omega,
        abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℚ) ≤ (Y-1)^(m-i)),
        abs_of_nonneg (by positivity : (0:ℚ) ≤ ((k+i).choose i : ℚ)),
        show A+1-(m-i)=(k+i)+(D+1) by omega,pow_add,mul_pow]
      have hz := mul_le_mul_of_nonneg_right (mul_le_mul hc ht (by positivity) (by positivity))
        (by positivity : (0:ℚ) ≤ (Y-1)^(m-i) * X^(m-i) * (X+V)^(D+1))
      rw [show X^m=X^i * X^(m-i) by rw [← pow_add,Nat.add_sub_of_le h]]
      refine Eq.trans_le ?_ (hz.trans_eq ?_) <;> ring
    _ ≤ _ := by
      conv_lhs => rw [← sum_range_reflect]
      rw [show Y*X+V=(Y-1)*X+(X+V) by ring,add_pow]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (range_mono (show m+1 ≤ A+1+1 by omega)) (fun _ _ _ => by positivity))
      refine le_of_eq (sum_congr rfl fun i hi => ?_)
      rw [show m-(m+1-1-i)=i by have := mem_range.mp hi;omega]

def pc (Y x y z : ℕ) : ℚ :=
  ((Y:ℚ)*((x+y+z:ℕ):ℚ))^(x+y+z) /
    ((x:ℚ)^x*((Y:ℚ)*((y+z:ℕ):ℚ))^y*((x:ℚ)+(Y:ℚ)*((y+z:ℕ):ℚ))^z)

theorem ph {Y x y z i j r : ℕ} (hY : (1:ℚ) < Y) (hB : (Y:ℚ) ≤ 2401)
    (he : i+j = (x+y)*r) (hi : x*r ≤ i) (hi' : i ≤ x*r+1)
    (hx : 0 < x) (hxy : x ≤ y+z) (hL : y+z ≤ 360) :
    |(F (half ((x+y+z)*r)) (-half (z*r)) i).eval (((Y:ℚ)-1)/4)| ≤ 2^36 * pc Y x y z ^ r := by
  let V : ℚ := (Y:ℚ)*((y+z:ℕ):ℚ)
  let X : ℚ := x
  let B : ℚ := (Y:ℚ)*((x+y+z:ℕ):ℚ)
  have hX : 1 ≤ X := by unfold X; exact_mod_cast hx
  have hX' : 0 < X := by linarith
  have hY' : 0 < (Y:ℚ) := by linarith
  have hV : X ≤ V := by
    have h : X ≤ ((y+z:ℕ):ℚ) := by unfold X; exact_mod_cast hxy
    unfold V
    nlinarith
  have hV' : 0 < V := hX'.trans_le hV
  have hL' : ((x+y+z:ℕ):ℚ) ≤ 720 := by exact_mod_cast (by omega : x+y+z ≤ 720)
  have hB' : B ≤ 2^36 := by unfold B; nlinarith
  have hB0 : 0 < B := by unfold B; positivity
  have hp := estimate (A:=(x+y+z)*r) (D:=z*r) (m:=i) (k:=j) (by rw [he,add_mul]) hY hX' hV'
  rw [show (Y:ℚ)*X+V=B by unfold X V B; push_cast; ring] at hp
  rw [add_mul] at he
  have hden : ((X^x * V^y * (X+V)^z)^r) ≤ X^i * V^j * (X+V)^(z*r+1) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_succ]
    rcases eq_or_lt_of_le hi with e | e
    · rw [← e,show j=y*r by omega,← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    · rw [show i=x*r+1 by omega,show y*r=j+1 by omega,pow_succ,pow_succ]
      calc
        _ = (X^(x*r) * V^j * (X+V)^(z*r)) * V := by ring
        _ ≤ (X^(x*r) * V^j * (X+V)^(z*r)) * (X*(X+V)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = _ := by ring
  change _ ≤ 2^36 * (B^(x+y+z) / (X^x * V^y * (X+V)^z)) ^ r
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hden (abs_nonneg _)).trans (hp.trans ?_)
  rw [pow_succ',pow_mul]
  exact mul_le_mul_of_nonneg_right hB' (by positivity)

end Erdos699.Peaks.Eight.AP.Interval.BinomialSharp
