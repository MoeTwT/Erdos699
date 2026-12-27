module

public import Erdos699.EightEarlyFlipHeight

/-!
# Scaling heights with a positive second parameter
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.AP.Flip
open Erdos699.Seven.Four
set_option Elab.async false
set_option maxHeartbeats 2800000

def pc (Y m l k : ℕ) : ℚ :=
  (((m:ℚ)+l)/l)^(m+l) * ((Y:ℚ)*l/m)^m * (((Y:ℚ)+1)/Y)^(m+k)

def qc (Y m l k v : ℕ) : ℚ :=
  (Y:ℚ)^(m+l) * (((Y:ℚ)+2)/Y)^(m+k) / (k-1).choose v

theorem ph {Y m l k i j r B : ℕ}
    (hY : (1:ℚ) < Y) (hB : (Y:ℚ) ≤ 2401) (hm : 0 < m)
    (hml : m ≤ l) (hl : l ≤ 8*m)
    (hA : (m+l)*r+B+1 = i+j) (hi : i ≤ m*r+1) (he : i+j = (m+k)*r) :
    |(F (half ((m+l)*r)) (half B) i).eval (((Y:ℚ)-1)/4)| ≤
      2^20 * pc Y m l k ^ r := by
  have h0 : (0:ℚ) < Y := by linarith
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  have hml' : (m:ℚ) ≤ l := by exact_mod_cast hml
  have hl' : (l:ℚ) ≤ 8*m := by exact_mod_cast hl
  have hl0 := hm'.trans_le hml'
  have hp := positive hA (by rw [add_mul]; omega) hY
    (show (0:ℚ) < m/(l:ℚ) by positivity) ((div_le_iff₀ hl0).mpr (by simpa))
  have h1 : (1:ℚ) ≤ Y*l/m := (le_div_iff₀ hm').mpr (by nlinarith)
  have h2 : ((m:ℚ)+l)/l ≤ 2 := (div_le_iff₀ hl0).mpr (by linarith)
  have h3 : (Y:ℚ)*l/m ≤ 2401*8 := (div_le_iff₀ hm').mpr (by nlinarith)
  rw [show (1:ℚ)+m/(l:ℚ)=(m+l)/l by field_simp;ring,
      show (1:ℚ)+1/Y=(Y+1)/Y by field_simp,he,
      mul_assoc _ (((1:ℚ)/(m/(l:ℚ)))^i), ← mul_pow,
      show (1:ℚ)/(m/(l:ℚ))*Y = Y*l/m by field_simp] at hp
  refine hp.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h1 hi) (by positivity)) (by positivity)).trans ?_)
  rw [pow_succ,pow_succ,pow_mul _ (m+l),pow_mul _ m,pow_mul _ (m+k),pc,
      mul_pow _ _ r,mul_pow _ _ r]
  have ht : ((m:ℚ)+l)/l * (Y*l/m) ≤ 2^20 :=
    (mul_le_mul h2 h3 (by positivity) (by norm_num)).trans (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity))
  exact le_of_eq (by ring)

theorem qh {Y m l k v i j r B : ℕ} {y : ℚ}
    (hY : (1:ℚ) < Y) (hB : (Y:ℚ) ≤ 2401) (hy : (Y:ℚ) = y^2)
    (hA : (m+l)*r+B+1 = i+j) (he : i+j = (m+k)*r)
    (hj : j ≤ (m+l)*r) (hk : (k-1)*r ≤ j)
    (hv : 6*v ≤ k-1) (hb : B+1=v*r) :
    |y^(2*((m+l)*r-j)+1) * (F (half B) (half ((m+l)*r)) j).eval (((Y:ℚ)-1)/4)| ≤
      2^20 * qc Y m l k v ^ r := by
  have h0 : (0:ℚ) < Y := by linarith
  have h1 : 6*(B+1) ≤ j := by
    rw [hb,← mul_assoc]
    exact (Nat.mul_le_mul_right _ hv).trans hk
  have hq := tail hA h1 hY
  have hd : ((k-1).choose v)^r ≤ j.choose (B+1) := by
    rw [hb]
    exact (choose_blocks ..).trans (Nat.choose_le_choose _ hk)
  have hD : (0:ℚ) < (k-1).choose v := by exact_mod_cast Nat.choose_pos (by omega : v ≤ k-1)
  have hf := (mul_le_mul_of_nonneg_right (show ((k-1).choose v:ℚ)^r ≤ j.choose (B+1)
    by exact_mod_cast hd) (abs_nonneg _)).trans hq
  have ht : |y|^(2*((m+l)*r-j)+1) * (Y:ℚ)^j = |y| * (Y:ℚ)^((m+l)*r) := by
    rw [pow_succ',pow_mul,sq_abs,← hy,mul_assoc,← pow_add,Nat.sub_add_cancel hj]
  have hu : |y| ≤ 2^20 := by rw [abs_le]; constructor <;> nlinarith
  rw [abs_mul,abs_pow,qc,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [mul_assoc,mul_comm _ (((k-1).choose v:ℚ)^r)]
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_
  rw [← mul_assoc,ht,he,show (1:ℚ)+2/Y=(Y+2)/Y by field_simp, mul_pow _ _ r,
    pow_mul _ (m+l), pow_mul _ (m+k), mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

end Erdos699.Peaks.Eight.AP.Flip
