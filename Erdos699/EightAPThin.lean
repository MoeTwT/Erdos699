module

public import Erdos699.EightAPScale
public import Erdos699.EightAPThinHeight
public import Erdos699.EightAPOddForms
public import Erdos699.EightAPOddDet

/-!
# Weighted cost comparisons for a small negative parameter
-/

@[expose] public section
noncomputable section

namespace Erdos699.Peaks.Eight.AP
open Erdos699.Seven.Four

def thinCheck (s : OddSeed) (u : CostRow) (Y W A D m k : ℕ) : Prop :=
  1 ≤ D ∧ 1 ≤ k ∧ A = m+k+D ∧ s.good ∧ 0 < s.t ∧ (Y:ℤ) = s.y^2 ∧ 1 < Y ∧ Y ≤ 100000 ∧ 1 ≤ W ∧
  u.a = s.a ∧ u.b = s.b ∧ u.c = 2 ∧
  u.x = s.e*(2*(A-k)) ∧ u.y = s.f*(m+k) ∧ u.z = s.g*(m+k) ∧
  u.H * (3^A * (2*Y)^m) ≤ u.J * 2^A ∧
  Y^A * (1+W)^D * (1+W)^k * Y^m ≤ u.J * (W^k * (Y-1)^m)

instance (s : OddSeed) (u : CostRow) (Y W A D m k : ℕ) : Decidable (thinCheck s u Y W A D m k) := by
  unfold thinCheck
  infer_instance

private def pCost (Y A m : ℕ) : ℚ := (3/2:ℚ)^A * (2*Y)^m

private def qCost (Y W A D m k : ℕ) : ℚ :=
  (Y:ℚ)^A * (1+(W:ℚ))^D * ((1+(W:ℚ))/W)^k * ((Y:ℚ)/(Y-1))^m

private theorem pHeight {Y A D m i j r : ℕ} (hY : (1:ℚ) < Y) (hB : (Y:ℚ) ≤ 100000)
    (hA : A*r = i+j+D*r) (hi : i ≤ m*r+1) :
    |(F (half (A*r)) (-half (D*r)) i).eval (((Y:ℚ)-1)/4)| ≤ 2^20 * pCost Y A m ^ r := by
  have hp := thin_positive hA hY
  have ht : 1 ≤ 2*(Y:ℚ) := by linarith
  refine hp.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hi) (by positivity)).trans ?_)
  rw [pow_succ,pow_succ,pow_mul _ A,pow_mul _ m,pCost,mul_pow _ _ r]
  calc
    _ = (3/2*(2*Y):ℚ) * (((3/2:ℚ)^A)^r * ((2*(Y:ℚ))^m)^r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (show (3/2*(2*Y):ℚ) ≤ 2^20 by linarith) (by positivity)

private theorem qHeight {Y W A D m k i j r : ℕ} {y : ℚ}
    (hY : (2:ℚ) ≤ Y) (hB : (Y:ℚ) ≤ 100000) (hy : (Y:ℚ) = y^2) (hW : (0:ℚ) < W)
    (hD : 1 ≤ D*r) (hA : A*r = i+j+D*r) (he : i+j = (m+k)*r) (hi : m*r ≤ i)
    (hi' : i ≤ m*r+1) :
    |y^(2*(A*r-j)+1) * (F (-half (D*r)) (half (A*r)) j).eval (((Y:ℚ)-1)/4)| ≤
      2^20 * qCost Y W A D m k ^ r := by
  have hy0 : (0:ℚ) < Y-1 := by linarith
  have hq := thin_negative hD hA hW (by linarith : (1:ℚ) < Y)
  rw [abs_mul,abs_pow]
  refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ |y|^(2*(A*r-j)+1))).trans ?_
  have hj : j ≤ k*r := by rw [add_mul] at he; omega
  have hb : |y| ≤ 2^19 := by rw [abs_le]; constructor <;> nlinarith
  have hw : (1:ℚ) ≤ (1+(W:ℚ))/W := (le_div_iff₀ hW).mpr (by linarith)
  have ht1 : (1:ℚ) ≤ (Y:ℚ)/(Y-1) := (le_div_iff₀ hy0).mpr (by linarith)
  have ht2 : (Y:ℚ)/(Y-1) ≤ 2 := (div_le_iff₀ hy0).mpr (by linarith)
  have hx : ((Y:ℚ)/(Y-1))^i ≤ ((Y:ℚ)/(Y-1))^(m*r) * 2 := by
    refine (pow_le_pow_right₀ ht1 hi').trans ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left ht2 (by positivity)
  have ht : |y|^(2*(A*r-j)+1) * (Y:ℚ)^j = |y| * (Y:ℚ)^(A*r) := by
    rw [pow_succ',pow_mul,sq_abs,← hy,mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : j ≤ A*r)]
  calc
    _ = (|y|^(2*(A*r-j)+1) * (Y:ℚ)^j) * (1+(W:ℚ))^(D*r) * ((1+(W:ℚ))/W)^j *
        ((Y:ℚ)/(Y-1))^i := by ring
    _ ≤ (2^19 * (Y:ℚ)^(A*r)) * (1+(W:ℚ))^(D*r) * ((1+(W:ℚ))/W)^(k*r) *
        (((Y:ℚ)/(Y-1))^(m*r)*2) := by
      rw [ht]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity))
        (pow_le_pow_right₀ hw hj) (by positivity) (by positivity)) hx (by positivity) (by positivity)
    _ = _ := by
      rw [qCost,mul_pow,mul_pow,mul_pow,pow_mul _ A,pow_mul _ D,pow_mul _ k,pow_mul _ m]
      ring

private theorem oddForms {s : OddSeed} {u : CostRow} {Y W A D m k i j r : ℕ} {c d : ℤ}
    (hu : thinCheck s u Y W A D m k) (hD : 1 ≤ D*r) (hi : m*r ≤ i)
    (hi' : i ≤ m*r+1) (he : i+j = (m+k)*r)
    (hn : (d:ℚ) * ((s.y:ℚ)^(2*(A*r-j)+1) *
      (F (-half (D*r)) (half (A*r)) j).eval (s.t:ℚ)) -
      c * (F (half (A*r)) (-half (D*r)) i).eval (s.t:ℚ) ≠ 0) :
    ∃ p q : ℤ, d*q-c*p ≠ 0 ∧ (u.a:ℤ)^(u.x*r+1) ∣ q ∧
      (u.b:ℤ)^(u.y*r+1) ∣ p+q ∧ (u.c:ℤ)^(u.z*r+1) ∣ p-q ∧
      |(p:ℚ)| ≤ 2^20 * pCost Y A m ^r ∧ |(q:ℚ)| ≤ 2^20 * qCost Y W A D m k ^r := by
  obtain ⟨_,_,ha,hs,_,hy,hY,hB,hW,h2,h3,h7,hx,hy',hz,_⟩ := hu
  have hA : A*r = i+j+D*r := by rw [ha,add_mul _ D,he]
  obtain ⟨p,q,hp,hq,ha',hb',hc'⟩ := odd_forms hs hD hA
  have hyy : (Y:ℚ) = (s.y:ℚ)^2 := by exact_mod_cast hy
  have ht : (s.t:ℚ) = ((Y:ℚ)-1)/4 := by
    have ht' : (s.y:ℚ)^2 = 1+4*(s.t:ℚ) := by exact_mod_cast hs.1
    linarith
  have hY' : (1:ℚ) < Y := by exact_mod_cast hY
  have hB' : (Y:ℚ) ≤ 100000 := by exact_mod_cast hB
  rw [h2,h3,h7,hx,hy',hz,mul_assoc s.f,mul_assoc s.g,← he]
  norm_num only [Nat.cast_ofNat]
  refine ⟨p,q,?_,(pow_dvd_pow _ ?_).trans ha',hb',hc',?_,?_⟩
  · intro h
    apply hn
    rw [← hp,← hq]
    exact_mod_cast h
  · have hj : j ≤ k*r := by rw [add_mul] at he; omega
    rw [mul_assoc,mul_assoc,Nat.sub_mul]
    gcongr
  · rw [hp,ht]
    exact pHeight hY' hB' hA hi'
  · rw [hq,ht]
    exact qHeight (by exact_mod_cast (by omega : 2 ≤ Y)) hB' hyy (by exact_mod_cast (by omega : 0 < W)) hD hA he hi hi'

private theorem approxThin {s : OddSeed} {u : CostRow} {Y W A D m k : ℕ}
    (h : thinCheck s u Y W A D m k) : approximants u (pCost Y A m) (qCost Y W A D m k) := by
  intro r hr c d hd
  have hD : 1 ≤ D*r := Nat.mul_pos h.1 hr
  have hk : 1 ≤ k*r := Nat.mul_pos h.2.1 hr
  have ha : A*r = m*r+k*r+D*r := by rw [h.2.2.1,add_mul,add_mul]
  have ht : (0:ℚ) < s.t := by exact_mod_cast h.2.2.2.2.1
  have hy : (s.y:ℚ)^2 = 1+4*(s.t:ℚ) := by exact_mod_cast h.2.2.2.1.1
  have hz := nonzero_odd (A:=A*r) (m:=m*r) (k:=k*r-1) (c:=c) ht hy hD (by omega) hd
  rcases hz with hz|hz
  · exact oddForms h hD le_rfl (by omega) (by rw [add_mul]; omega) hz
  · exact oddForms h hD (by omega) le_rfl (by rw [add_mul]; omega) hz

theorem readyThin {s : OddSeed} {u : CostRow} {Y W A D m k : ℕ}
    (hv : u.valid) (hu : thinCheck s u Y W A D m k) : u.ready := by
  have approx := approxThin hu
  obtain ⟨_,_,_,_,_,_,hY,_,hW,_,_,_,_,_,_,hp,hq⟩ := hu
  have hy : (0:ℚ) < Y-1 := sub_pos.mpr (by exact_mod_cast hY)
  have hw : (0:ℚ) < W := by exact_mod_cast (by omega : 0 < W)
  rw [← mul_assoc,mul_comm u.J] at hp
  rw [mul_comm u.J] at hq
  refine ready_of_approximants hv.2.1 (by unfold pCost; positivity)
    (by unfold qCost; positivity) ?_ ?_ approx
  · rw [pCost,div_pow]
    field_simp
    exact_mod_cast hp
  · rw [qCost,div_pow,div_pow]
    field_simp
    rw [show (Y:ℚ)-1 = ((Y-1:ℕ):ℚ) by rw [Nat.cast_sub (by omega : 1 ≤ Y)]; norm_num]
    exact_mod_cast hq

theorem ready9 {u : CostRow} {A D m k : ℕ} (hv : u.valid)
    (hu : thinCheck ⟨20,9,3,5,2,1,2⟩ u 81 32 A D m k) : u.ready := readyThin hv hu

theorem ready49tight {u : CostRow} {A D m k : ℕ} (hv : u.valid)
    (hu : thinCheck ⟨600,49,7,5,2,2,3⟩ u 2401 10 A D m k) : u.ready := readyThin hv hu

end Erdos699.Peaks.Eight.AP
