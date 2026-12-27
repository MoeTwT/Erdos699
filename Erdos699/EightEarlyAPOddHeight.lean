module

public import Erdos699.EightAPThin

/-!
# Heights for the shifted family with an arbitrary positive denominator
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.AP.Interval.Shift
open Erdos699.Seven.Four
set_option Elab.async false
set_option maxHeartbeats 1500000

def Check (s : OddSeed) (u : CostRow) (Y x y z G W : ℕ) : Prop :=
  75500 ≤ u.t ∧ s.good ∧ 0 < s.t ∧ (Y:ℤ) = s.y^2 ∧ 1 < Y ∧ Y ≤ 2401 ∧
  0 < s.a ∧ s.a ≤ 7 ∧ 0 < s.b ∧ s.b ≤ 7 ∧
  u.a = s.a ∧ u.b = s.b ∧ u.c = 2 ∧
  u.x = s.e*(2*(x+z)) ∧ u.y = s.f*(x+y) ∧ u.z = s.g*(x+y) ∧
  u.H * (3^(x+y+z) * (2*Y)^x) ≤ u.J * G * 2^(x+y+z) ∧
  Y^(x+y+z) * (1+W)^z * (1+W)^y * Y^x ≤ u.J * G * (W^y * (Y-1)^x) ∧ 0 < W

instance (s : OddSeed) (u : CostRow) (Y x y z G W : ℕ) :
    Decidable (Check s u Y x y z G W) := by
  unfold Check
  infer_instance

def pc (Y x y z : ℕ) : ℚ := (3/2:ℚ)^(x+y+z) * (2*Y)^x

def qc (Y x y z W : ℕ) : ℚ :=
  (Y:ℚ)^(x+y+z) * (1+W:ℚ)^z * ((1+W:ℚ)/W)^y * ((Y:ℚ)/(Y-1))^x

theorem ph {Y x y z i j r : ℕ} (hY : (1:ℚ) < Y) (hB : (Y:ℚ) ≤ 2401)
    (he : i+j = (x+y)*r) (hi : i ≤ x*r+1) :
    |(F (half ((x+y+z)*r)) (-half (z*r)) i).eval (((Y:ℚ)-1)/4)| ≤ 2^36 * pc Y x y z ^ r := by
  have hp := thin_positive (D:=z*r) (A:=(x+y+z)*r) (m:=i) (k:=j) (by rw [he,add_mul]) hY
  have ht : 1 ≤ 2*(Y:ℚ) := by linarith
  refine hp.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hi) (by positivity)).trans ?_)
  rw [pow_succ,pow_succ,pow_mul _ (x+y+z),pow_mul _ x,pc,mul_pow _ _ r]
  calc
    _ = ((3/2)*(2*Y):ℚ) * (((3/2:ℚ)^(x+y+z))^r * ((2*(Y:ℚ))^x)^r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (show ((3/2)*(2*Y):ℚ) ≤ 2^36 by linarith) (by positivity)

theorem qh {Y x y z W i j r : ℕ} {b : ℚ}
    (hY : (2:ℚ) ≤ Y) (hB : (Y:ℚ) ≤ 2401) (hy : (Y:ℚ) = b^2)
    (he : i+j = (x+y)*r) (hi : x*r ≤ i) (hi' : i ≤ x*r+1)
    (hW : (0:ℚ) < W) (hz : 0 < z*r) :
    |b^(2*((x+y+z)*r-j)+1) * (F (-half (z*r)) (half ((x+y+z)*r)) j).eval (((Y:ℚ)-1)/4)| ≤
      2^36 * qc Y x y z W ^ r := by
  have hy0 : (0:ℚ) < Y-1 := by linarith
  have hq := thin_negative (D:=z*r) (A:=(x+y+z)*r) (m:=i) (k:=j)
    hz (by rw [he,add_mul]) hW (by linarith : (1:ℚ) < Y)
  rw [abs_mul,abs_pow]
  refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ |b|^(2*((x+y+z)*r-j)+1))).trans ?_
  rw [add_mul] at he
  have hj : j ≤ y*r := by omega
  have hj' : j ≤ (x+y+z)*r := by rw [add_mul,add_mul];omega
  have hb : |b| ≤ 49 := by rw [abs_le]; constructor <;> nlinarith
  have ht1 : (1:ℚ) ≤ (Y:ℚ)/(Y-1) := (le_div_iff₀ hy0).mpr (by linarith)
  have ht2 : (Y:ℚ)/(Y-1) ≤ 2 := (div_le_iff₀ hy0).mpr (by linarith)
  have hx : ((Y:ℚ)/(Y-1))^i ≤ ((Y:ℚ)/(Y-1))^(x*r) * 2 := by
    refine (pow_le_pow_right₀ ht1 hi').trans ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left ht2 (by positivity)
  have ht : |b|^(2*((x+y+z)*r-j)+1) * (Y:ℚ)^j = |b| * (Y:ℚ)^((x+y+z)*r) := by
    rw [pow_succ',pow_mul,sq_abs,← hy,mul_assoc,← pow_add,Nat.sub_add_cancel hj']
  have hw : 1 ≤ (1+W:ℚ)/W := (le_div_iff₀ hW).mpr (by linarith)
  calc
    _ = (|b|^(2*((x+y+z)*r-j)+1) * (Y:ℚ)^j) * (1+W:ℚ)^(z*r) * ((1+W:ℚ)/W)^j *
        ((Y:ℚ)/(Y-1))^i := by ring
    _ ≤ (49 * (Y:ℚ)^((x+y+z)*r)) * (1+W:ℚ)^(z*r) * ((1+W:ℚ)/W)^(y*r) *
        (((Y:ℚ)/(Y-1))^(x*r)*2) := by
      rw [ht]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity))
        (pow_le_pow_right₀ hw hj) (by positivity) (by positivity)) hx (by positivity) (by positivity)
    _ = (49*2) * qc Y x y z W ^r := by
      rw [qc,mul_pow,mul_pow,mul_pow,pow_mul _ (x+y+z),pow_mul _ z,pow_mul _ y,pow_mul _ x]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by unfold qc; positivity)

theorem upper_constants {s : OddSeed} {u : CostRow} {Y x y z G W : ℕ}
    (hu : Check s u Y x y z G W) :
    u.H * pc Y x y z ≤ (u.J:ℚ)*G ∧ qc Y x y z W ≤ (u.J:ℚ)*G := by
  obtain ⟨_,_,_,_,hY,_,_,_,_,_,_,_,_,_,_,_,hp,hq,hW⟩ := hu
  have hy : (0:ℚ) < Y-1 := sub_pos.mpr (by exact_mod_cast hY)
  constructor
  · rw [pc,div_pow,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact_mod_cast hp
  · rw [qc,div_pow,div_pow,← mul_div_assoc ((Y:ℚ)^(x+y+z)*(1+W:ℚ)^z),div_mul_div_comm,
      div_le_iff₀ (by positivity)]
    rw [show (Y:ℚ)-1 = ((Y-1:ℕ):ℚ) by rw [Nat.cast_sub (by omega : 1 ≤ Y)]; norm_num]
    exact_mod_cast hq

end Erdos699.Peaks.Eight.AP.Interval.Shift
