module

public import Erdos699.EightBinomialQ
public import Erdos699.EightEarlyAPTrimBound
import all Erdos699.EightAPWeighted
import all Erdos699.EightAPThinHeight

/-!
# Arithmetic progression bounds using the finite binomial estimate

Use a free positive weight in the second form. Its exponential factor
is Y + (Y−1)W. The first form uses a binomial expansion with weight
x/(y+z), chosen for the given exponents.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.AP.Interval.Binomial
open Erdos699.Seven.Four Finset

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

def qc (Y x y z W : ℕ) : ℚ :=
  ((Y:ℚ)+((Y-1:ℕ):ℚ)*W)^(x+y+z) / ((W:ℚ)^y*(1+W:ℚ)^x)

theorem qh {Y x y z W i j r : ℕ} {b : ℚ}
    (hY : (2:ℚ) ≤ Y) (hB : (Y:ℚ) ≤ 2401) (hy : (Y:ℚ) = b^2)
    (he : i+j = (x+y)*r) (hi : x*r ≤ i)
    (hW : (0:ℚ) < W) (hw : W ≤ 1024) (hz : x+y+z ≤ Y*z) :
    |b^(2*((x+y+z)*r-j)+1) * (F (-half (z*r)) (half ((x+y+z)*r)) j).eval (((Y:ℚ)-1)/4)| ≤
      2^36 * qc Y x y z W ^ r := by
  have hY0 : 0 < (Y:ℚ) := by linarith
  have hY1 : (1:ℚ) ≤ Y := by linarith
  have hz' : (((x+y+z)*r:ℕ):ℚ) ≤ (Y:ℚ)*((z*r:ℕ):ℚ) := by
    exact_mod_cast (show (x+y+z)*r ≤ Y*(z*r) by rw [← mul_assoc]; exact Nat.mul_le_mul_right r hz)
  have hq := BinomialQ.estimate (D:=z*r) (A:=(x+y+z)*r) (m:=i) (k:=j)
    (by rw [he,add_mul]) hY1 hW.le hz'
  rw [add_mul] at he
  have hj : j ≤ y*r := by omega
  have hj' : j ≤ (x+y+z)*r := by rw [add_mul,add_mul];omega
  have hb : |b| ≤ 49 := by rw [abs_le]; constructor <;> nlinarith
  have ht : |b|^(2*((x+y+z)*r-j)+1) * (Y:ℚ)^j = |b| * (Y:ℚ)^((x+y+z)*r) := by
    rw [pow_succ',pow_mul,sq_abs,← hy,mul_assoc,← pow_add,Nat.sub_add_cancel hj']
  let L : ℚ := 1+(1-1/(Y:ℚ))*W
  have hl : 0 ≤ L := by
    have : 0 ≤ 1-1/(Y:ℚ) := sub_nonneg.mpr ((div_le_iff₀ hY0).mpr (by linarith))
    unfold L
    positivity
  have hl' : L ≤ 1+W := by unfold L; nlinarith [div_pos (one_pos (α:=ℚ)) hY0]
  have hscale : (Y:ℚ)*L = (Y:ℚ)+((Y-1:ℕ):ℚ)*W := by
    rw [Nat.cast_sub (show 1 ≤ Y by exact_mod_cast hY1),Nat.cast_one]
    unfold L
    field_simp
  have hcoef : |b| * L ≤ 2^36 := by
    have hw' : (W:ℚ) ≤ 1024 := by exact_mod_cast hw
    exact (mul_le_mul hb hl' hl (by norm_num)).trans (by linarith)
  have hden : ((W:ℚ)^y * (1+W:ℚ)^x)^r ≤ (W:ℚ)^j * (1+W:ℚ)^i := by
    rw [mul_pow,← pow_mul,← pow_mul]
    let m := y*r-j
    have h0 : y*r=j+m := by unfold m;omega
    have h1 : i=x*r+m := by omega
    rw [h0,h1,pow_add,pow_add]
    have hm : (W:ℚ)^m ≤ (1+W:ℚ)^m := pow_le_pow_left₀ hW.le (by linarith) m
    rw [mul_assoc,mul_comm ((W:ℚ)^m)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)
  rw [qc,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),abs_mul,abs_pow]
  refine (mul_le_mul_of_nonneg_left hden (by positivity)).trans ?_
  rw [mul_assoc,← mul_assoc (|_|:ℚ)]
  refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans ?_
  rw [← mul_assoc,ht,← hscale,pow_succ _ ((x+y+z)*r),← pow_mul,mul_pow]
  change |b| * (Y:ℚ)^((x+y+z)*r) * (L^((x+y+z)*r) * L) ≤ _
  rw [show |b| * (Y:ℚ)^((x+y+z)*r) * (L^((x+y+z)*r) * L) =
      |b| * L * ((Y:ℚ)^((x+y+z)*r) * L^((x+y+z)*r)) by ring]
  exact mul_le_mul_of_nonneg_right hcoef (by positivity)


private theorem first_estimate {A D m k : ℕ} (he : A = m+k+D) {Y t : ℚ} (hY : 1 < Y)
    (ht : 0 < t) :
    |(F (half A) (-half D) m).eval ((Y-1)/4)| ≤ (1+t)^(A+1) * (Y/t)^m := by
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
      refine (mul_le_mul_of_nonneg_right (coeff_weight (by omega : m ≤ A+1) ht)
        (by positivity : (0:ℚ) ≤ Y^m)).trans_eq ?_
      rw [mul_assoc,← mul_pow,show 1/t*Y=Y/t by ring]

def pc (Y x y z : ℕ) : ℚ :=
  ((((x+y+z:ℕ):ℚ))/((y+z:ℕ):ℚ))^(x+y+z) * ((Y:ℚ)*((y+z:ℕ):ℚ)/x)^x

theorem ph {Y x y z i j r : ℕ} (hY : (1:ℚ) < Y) (hB : (Y:ℚ) ≤ 2401)
    (he : i+j = (x+y)*r) (hi : i ≤ x*r+1) (hx : 0 < x) (hxy : x ≤ y+z) (hL : y+z ≤ 360) :
    |(F (half ((x+y+z)*r)) (-half (z*r)) i).eval (((Y:ℚ)-1)/4)| ≤ 2^36 * pc Y x y z ^ r := by
  let t : ℚ := (x:ℚ)/((y+z:ℕ):ℚ)
  have hx' : (1:ℚ) ≤ x := by exact_mod_cast hx
  have hyz : 0 < ((y+z:ℕ):ℚ) := by exact_mod_cast (by omega : 0 < y+z)
  have hL' : ((y+z:ℕ):ℚ) ≤ 360 := by exact_mod_cast hL
  have ht : 0 < t := by unfold t; positivity
  have hs : t ≤ 1 := by
    unfold t
    rw [div_le_iff₀ hyz,one_mul]
    exact_mod_cast hxy
  have hp := first_estimate (A:=(x+y+z)*r) (D:=z*r) (m:=i) (k:=j) (by rw [he,add_mul]) hY ht
  have hgt : 1 ≤ (Y:ℚ)/t := (le_div_iff₀ ht).mpr (by linarith)
  have hlt : (Y:ℚ)/t ≤ 2401*360 := by
    rw [div_le_iff₀ ht]
    unfold t
    rw [← mul_div_assoc,le_div_iff₀ hyz]
    nlinarith
  have hpc : pc Y x y z = (1+t)^(x+y+z)*((Y:ℚ)/t)^x := by
    have h1 : 1+t=(((x+y+z:ℕ):ℚ))/((y+z:ℕ):ℚ) := by
      unfold t
      have heq : (((x+y+z:ℕ):ℚ)) = (x:ℚ)+((y+z:ℕ):ℚ) := by push_cast; ring
      rw [heq,add_div,div_self hyz.ne',add_comm]
    rw [pc,h1]
    unfold t
    rw [div_div_eq_mul_div]
  refine hp.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hgt hi) (by positivity)).trans ?_)
  rw [hpc,pow_succ,pow_succ,pow_mul _ (x+y+z),pow_mul _ x,mul_pow _ _ r]
  calc
    _ = ((1+t)*((Y:ℚ)/t)) * (((1+t)^(x+y+z))^r * (((Y:ℚ)/t)^x)^r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

end Erdos699.Peaks.Eight.AP.Interval.Binomial
