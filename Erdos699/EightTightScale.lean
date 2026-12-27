module

public import Erdos699.EightTightHeight
import all Erdos699.EightAPWeighted

/-!
# Estimates for the two scaled forms at the odd seed 9
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.AP.Tight
open Erdos699.Seven.Four
set_option Elab.async false
set_option maxHeartbeats 3000000

def pc (m l k : ℕ) : ℚ :=
  (((m:ℚ)+l)/l)^(m+l) * (80*l/(m:ℚ))^m * (80*l/(80*(l:ℚ)-m))^k

def qc (m l k v : ℕ) : ℚ :=
  (81:ℚ)^(m+l) * (80/81)^(k-1) * (80/78)^m / (k-1).choose v

theorem ph {m l k i j r B : ℕ}
    (hm : 0 < m) (hml : m ≤ l) (hl : l ≤ 8*m)
    (hA : (m+l)*r+B+1 = i+j) (hi : i ≤ m*r+1) (hj : j ≤ k*r) :
    |(F (half ((m+l)*r)) (half B) i).eval ((81-1)/4)| ≤
      2^20 * pc m l k ^ r := by
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  have hml' : (m:ℚ) ≤ l := by exact_mod_cast hml
  have hl' : (l:ℚ) ≤ 8*m := by exact_mod_cast hl
  have hl0 := hm'.trans_le hml'
  let t := (m:ℚ)/l
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1 := (div_le_iff₀ hl0).mpr (by simpa)
  have hI : i ≤ (m+l)*r+1 := by rw [add_mul]; omega
  have hp := weighted_form (n:=i) (k:=j) (a:=half ((m+l)*r)) (b:=half B)
    (W:=(1+t)^((m+l)*r+1)*(1/t)^i) (t:=t) (D:=1)
    (by rw [half_sum,hA]) (by norm_num) (by positivity) ht.le (by linarith)
    (by
      intro a ha
      rw [one_mul]
      refine (choose_half_le ((Nat.sub_le i a).trans hI)).trans
        ((coeff_weight ((Nat.sub_le i a).trans hI) ht).trans_eq ?_)
      rw [pow_sub₀ _ (by positivity) ha, one_div, inv_pow, inv_pow]
      field_simp)
  rw [one_mul, mul_assoc _ ((1/t)^i), ← mul_pow] at hp
  have hb : 1 ≤ 1/t*80 := by rw [one_div,inv_mul_eq_div,le_div_iff₀ ht]; linarith
  have hc : 1 ≤ 1/(1-t/80) := (le_div_iff₀ (by linarith : 0 < 1-t/80)).mpr (by linarith)
  have hf : 1/(1-t/80) ≤ 2 := (div_le_iff₀ (by linarith : 0 < 1-t/80)).mpr (by linarith)
  have hd : 1/t*80 ≤ 640 := by
    rw [one_div,inv_mul_eq_div,div_le_iff₀ ht]
    unfold t
    rw [← mul_div_assoc,le_div_iff₀ hl0]
    linarith
  have ht1 : (1+t)*(1/t*80)*(1/(1-t/80)) ≤ 2^20 :=
    (mul_le_mul (mul_le_mul (by linarith : 1+t ≤ 2) hd (by positivity) (by norm_num))
       hf (by positivity) (by norm_num)).trans (by norm_num)
  refine hp.trans ?_
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hi)
    (by positivity)) (pow_le_pow_right₀ hc (Nat.succ_le_succ hj)) (by positivity)
    (by positivity)) ?_
  have hden : 0 < 80*(l:ℚ)-m := by linarith
  have hpc : pc m l k = (1+t)^(m+l) * (1/t*80)^m * (1/(1-t/80))^k := by
    unfold pc t
    rw [show 1+(m:ℚ)/l=(m+l)/l by field_simp; ring,
        show 1/((m:ℚ)/l)*80=80*l/m by field_simp,
        show 1/(1-((m:ℚ)/l)/80)=80*l/(80*l-m) by field_simp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht1 (show 0 ≤ pc m l k ^ r by rw [hpc]; positivity))
  rw [hpc, pow_succ, pow_succ, pow_succ, pow_mul _ (m+l), pow_mul _ m, pow_mul _ k,
    mul_pow _ _ r, mul_pow _ _ r]
  exact le_of_eq (by ring)

theorem qh {m l k v i j r B : ℕ} {y : ℚ}
    (hy : (81:ℚ) = y^2)
    (hA : (m+l)*r+B+1 = i+j) (hi : i ≤ m*r+1)
    (hj : j ≤ (m+l)*r) (hk : (k-1)*r ≤ j)
    (hv : 6*v ≤ k-1) (hb : B+1=v*r) :
    |y^(2*((m+l)*r-j)+1) * (F (half B) (half ((m+l)*r)) j).eval ((81-1)/4)| ≤
      2^20 * qc m l k v ^ r := by
  have h1 : 6*(B+1) ≤ j := by
    rw [hb,← mul_assoc]
    exact (Nat.mul_le_mul_right _ hv).trans hk
  have hq := weighted_form (n:=j) (k:=i) (a:=half B) (b:=half ((m+l)*r))
    (W:=1) (t:=2) (D:=(j.choose (B+1):ℚ))
    (by rw [add_comm,half_sum,hA,add_comm i]) (by positivity) (by norm_num)
    (by norm_num) (by norm_num) (by
      intro a ha
      rw [one_mul]
      exact choose_drop h1 ha)
  rw [one_mul,show (1:ℚ)/(1-2/80)=80/78 by norm_num] at hq
  have hd : ((k-1).choose v)^r ≤ j.choose (B+1) := by
    rw [hb]
    exact (choose_blocks ..).trans (Nat.choose_le_choose _ hk)
  have hf := (mul_le_mul_of_nonneg_right (show ((k-1).choose v:ℚ)^r ≤ j.choose (B+1)
    by exact_mod_cast hd) (abs_nonneg _)).trans hq
  have ht : |y|^(2*((m+l)*r-j)+1) * (80:ℚ)^j =
      |y| * (81:ℚ)^((m+l)*r) * (80/81)^j := by
    rw [pow_succ',pow_mul,sq_abs,← hy,div_pow,← mul_div_assoc,
      show (81:ℚ)^((m+l)*r)=81^((m+l)*r-j)*81^j by rw [← pow_add,Nat.sub_add_cancel hj]]
    field_simp
  have hu : |y| ≤ 10 := by rw [abs_le];constructor <;> nlinarith
  have hD : (0:ℚ) < (k-1).choose v := by exact_mod_cast Nat.choose_pos (by omega : v ≤ k-1)
  rw [abs_mul,abs_pow,qc,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [mul_assoc,mul_comm _ (((k-1).choose v:ℚ)^r)]
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_
  rw [← mul_assoc,ht]
  refine le_trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hu (by positivity))
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by positivity) (by positivity))
    (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hi)) (by positivity) (by positivity)) ?_
  have hunit : (10:ℚ)*(80/78)*(80/78) ≤ 2^20 := by norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hunit (by positivity))
  rw [pow_succ,pow_succ,pow_mul _ (m+l),pow_mul _ (k-1),pow_mul _ m,
    mul_pow _ _ r, mul_pow _ _ r]
  exact le_of_eq (by ring)

end Erdos699.Peaks.Eight.AP.Tight
