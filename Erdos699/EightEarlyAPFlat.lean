module

public import Erdos699.EightAPThin

/-!
# Upper bounds with constant negative parameter
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Four
set_option Elab.async false
set_option maxHeartbeats 1600000

def flatCheck (s : OddSeed) (u : CostRow) (Y : ℕ) : Prop :=
  77155 ≤ u.t ∧ s.good ∧ 0 < s.t ∧ (Y:ℤ) = s.y^2 ∧ 1 < Y ∧ Y ≤ 2401 ∧
  0 < s.a ∧ s.a ≤ 7 ∧ 0 < s.b ∧ s.b ≤ 7 ∧
  u.a = s.a ∧ u.b = s.b ∧ u.c = 2 ∧
  u.x = s.e*120 ∧ u.y = s.f*180 ∧ u.z = s.g*180 ∧
  u.H * (3^180 * (2*Y)^60) ≤ u.J * 800000 * 2^180 ∧
  Y^180 * 20001^120 * Y^60 ≤ u.J * 800000 * (20000^120 * (Y-1)^60)

instance (s : OddSeed) (u : CostRow) (Y : ℕ) : Decidable (flatCheck s u Y) := by
  unfold flatCheck
  infer_instance

def pc (Y : ℕ) : ℚ := (3/2:ℚ)^180 * (2*Y)^60

def qc (Y : ℕ) : ℚ := (Y:ℚ)^180 * (20001/20000:ℚ)^120 * ((Y:ℚ)/(Y-1))^60

theorem ph {Y i j r : ℕ} (hY : (1:ℚ) < Y) (hB : (Y:ℚ) ≤ 2401)
    (he : i+j = 180*r) (hi : i ≤ 60*r+1) :
    |(F (half (180*r+1)) (-half 1) i).eval (((Y:ℚ)-1)/4)| ≤ 2^36 * pc Y ^ r := by
  have hp := thin_positive (D:=1) (A:=180*r+1) (m:=i) (k:=j) (by omega) hY
  have ht : 1 ≤ 2*(Y:ℚ) := by linarith
  refine hp.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hi) (by positivity)).trans ?_)
  rw [pow_succ,pow_succ,pow_succ,pow_mul _ 180,pow_mul _ 60,pc,mul_pow _ _ r]
  calc
    _ = ((3/2)^2*(2*Y):ℚ) * (((3/2:ℚ)^180)^r * ((2*(Y:ℚ))^60)^r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (show ((3/2)^2*(2*Y):ℚ) ≤ 2^36 by linarith) (by positivity)

theorem qh {Y i j r : ℕ} {y : ℚ}
    (hY : (2:ℚ) ≤ Y) (hB : (Y:ℚ) ≤ 2401) (hy : (Y:ℚ) = y^2)
    (he : i+j = 180*r) (hi : 60*r ≤ i) (hi' : i ≤ 60*r+1) :
    |y^(2*(180*r+1-j)+1) * (F (-half 1) (half (180*r+1)) j).eval (((Y:ℚ)-1)/4)| ≤
      2^36 * qc Y ^ r := by
  have hy0 : (0:ℚ) < Y-1 := by linarith
  have hq := thin_negative (D:=1) (A:=180*r+1) (m:=i) (k:=j)
    le_rfl (by omega) (by norm_num : (0:ℚ) < 20000) (by linarith : (1:ℚ) < Y)
  rw [abs_mul,abs_pow]
  refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ |y|^(2*(180*r+1-j)+1))).trans ?_
  have hj : j ≤ 120*r := by omega
  have hb : |y| ≤ 49 := by rw [abs_le]; constructor <;> nlinarith
  have ht1 : (1:ℚ) ≤ (Y:ℚ)/(Y-1) := (le_div_iff₀ hy0).mpr (by linarith)
  have ht2 : (Y:ℚ)/(Y-1) ≤ 2 := (div_le_iff₀ hy0).mpr (by linarith)
  have hx : ((Y:ℚ)/(Y-1))^i ≤ ((Y:ℚ)/(Y-1))^(60*r) * 2 := by
    refine (pow_le_pow_right₀ ht1 hi').trans ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left ht2 (by positivity)
  have ht : |y|^(2*(180*r+1-j)+1) * (Y:ℚ)^j = |y| * (Y:ℚ)^(180*r+1) := by
    rw [pow_succ',pow_mul,sq_abs,← hy,mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : j ≤ 180*r+1)]
  calc
    _ = (|y|^(2*(180*r+1-j)+1) * (Y:ℚ)^j) * 20001 * (20001/20000)^j *
        ((Y:ℚ)/(Y-1))^i := by ring
    _ ≤ (49 * (Y:ℚ)^(180*r+1)) * 20001 * (20001/20000)^(120*r) *
        (((Y:ℚ)/(Y-1))^(60*r)*2) := by
      rw [ht]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity))
        (pow_le_pow_right₀ (by norm_num) hj) (by positivity) (by positivity)) hx (by positivity) (by positivity)
    _ = (49*(Y:ℚ)*20001*2) * qc Y ^r := by
      rw [pow_succ,qc,mul_pow,mul_pow,pow_mul _ 180,pow_mul _ 120,pow_mul _ 60]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by unfold qc; positivity)

theorem upper_constants {s : OddSeed} {u : CostRow} {Y : ℕ} (hu : flatCheck s u Y) :
    u.H * pc Y ≤ (u.J:ℚ)*800000 ∧ qc Y ≤ (u.J:ℚ)*800000 := by
  obtain ⟨_,_,_,_,hY,_,_,_,_,_,_,_,_,_,_,_,hp,hq⟩ := hu
  have hy : (0:ℚ) < Y-1 := sub_pos.mpr (by exact_mod_cast hY)
  constructor
  · rw [pc,div_pow,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact_mod_cast hp
  · rw [qc,div_pow,div_pow,← mul_div_assoc ((Y:ℚ)^180),div_mul_div_comm,div_le_iff₀ (by positivity)]
    rw [show (Y:ℚ)-1 = ((Y-1:ℕ):ℚ) by rw [Nat.cast_sub (by omega : 1 ≤ Y)]; norm_num]
    exact_mod_cast hq

end Erdos699.Peaks.Eight.AP.Interval
