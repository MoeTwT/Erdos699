module

public import Erdos699.EightAPScale
public import Erdos699.EightAPDet

/-!
# Weighted four-point comparisons with middle seed 8

The prime 2 is at the middle position. The prime 3 uses the sum of
the forms, and 7 uses their difference.
-/

@[expose] public section
noncomputable section

namespace Erdos699.Peaks.Eight.AP
open Erdos699.Seven.Four

def evenCheck (u : CostRow) (A D m k : ℕ) : Prop :=
  1 ≤ D ∧ 1 ≤ k ∧ A = m+k+D ∧
  u.a = 2 ∧ u.b = 3 ∧ u.c = 7 ∧ u.x+8*k = 6*A+2*m ∧ u.y = 2*(m+k) ∧ u.z = m+k ∧
  u.H * (7^A * 640^m * 65^(m+k)) ≤ u.J * (5^A * 64^(m+k)) ∧
  2^(6*A+2*m) * 10^D * 10^k * 65^(m+k) ≤ u.J * (3^D * 7^k * 64^(m+k))

instance (u : CostRow) (A D m k : ℕ) : Decidable (evenCheck u A D m k) := by
  unfold evenCheck
  infer_instance

private def pCost (A m k : ℕ) : ℚ := (7/5:ℚ)^A * 640^m * (65/64)^(m+k)

private def qCost (A D m k : ℕ) : ℚ :=
  2^(6*A+2*m) * (10/3:ℚ)^D * (10/7)^k * (65/64)^(m+k)

private theorem pHeight {A D m k i j r : ℕ} (hD : 1 ≤ D*r)
    (hA : A*r = i+j+D*r) (he : i+j = (m+k)*r) (hi : i ≤ m*r+1) :
    |(form (half_int (A*r)) (neg_int hD) i : ℚ)| ≤ 2^20 * pCost A m k ^ r := by
  have hp := positive_height hA (by norm_num : (1:ℚ) < 64)
  rw [show (1+1/64:ℚ)=65/64 by norm_num,he,show ((64:ℚ)-1)/4=63/4 by norm_num] at hp
  rw [form_eq,abs_mul,abs_of_nonneg (by positivity : (0:ℚ) ≤ 4^i)]
  refine (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℚ) ≤ 4^i)).trans ?_
  refine le_trans ?_ (scaled_left (Y:=640) (Z:=65/64) (by norm_num) (by norm_num) hi (by norm_num))
  rw [show (640:ℚ)=4*(5/2)*64 by norm_num,mul_pow,mul_pow]
  exact le_of_eq (by ring)

private theorem qHeight {A D m k i j E r : ℕ} (hD : 1 ≤ D*r)
    (hA : A*r = i+j+D*r) (he : i+j = (m+k)*r) (hi : i ≤ m*r+1)
    (hlo : m*r ≤ i) (hs : 2*j+E = 2*i+3*(2*(A*r-j)+1)) :
    |((2^E * form (neg_int hD) (half_int (A*r)) j : ℤ) : ℚ)| ≤
      2^20 * qCost A D m k ^ r := by
  have hq := negative_height hD hA (by norm_num : (1:ℚ) < 64)
  rw [show (1+1/64:ℚ)=65/64 by norm_num,he,show ((64:ℚ)-1)/4=63/4 by norm_num] at hq
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,form_eq,abs_mul,abs_mul,
    abs_of_nonneg (by positivity : (0:ℚ) ≤ 4^j),abs_of_nonneg (by positivity : (0:ℚ) ≤ 2^E)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq
    (by positivity : (0:ℚ) ≤ 4^j)) (by positivity : (0:ℚ) ≤ 2^E)).trans ?_
  have hj : j ≤ k*r := by rw [add_mul] at he; omega
  have ht : E+8*j ≤ 20+(6*A+2*m)*r := by
    rw [add_mul, mul_assoc, mul_assoc]
    omega
  calc
    _ = 2^(E+8*j) * (10/3:ℚ)^(D*r) * (10/7)^j * (65/64)^((m+k)*r) := by
      rw [pow_add _ E,pow_mul _ 8,show (2:ℚ)^8=4*64 by norm_num,mul_pow]
      ring
    _ ≤ 2^(20+(6*A+2*m)*r) * (10/3:ℚ)^(D*r) * (10/7)^(k*r) * (65/64)^((m+k)*r) := by
      gcongr <;> norm_num
    _ = _ := by
      rw [qCost,mul_pow,mul_pow,mul_pow,pow_add _ 20,pow_mul _ (6*A+2*m),
        pow_mul _ D,pow_mul _ k,pow_mul _ (m+k)]
      ring

private theorem evenForms {u : CostRow} {A D m k i j E r : ℕ} {c d : ℤ}
    (hu : evenCheck u A D m k) (hD : 1 ≤ D*r)
    (hi : m*r ≤ i) (hi' : i ≤ m*r+1) (he : i+j = (m+k)*r)
    (hs : 2*j+E = 2*i+3*(2*(A*r-j)+1))
    (hn : d * (2^E * form (neg_int hD) (half_int (A*r)) j) -
      c * form (half_int (A*r)) (neg_int hD) i ≠ 0) :
    ∃ p q : ℤ, d*q-c*p ≠ 0 ∧ (u.a:ℤ)^(u.x*r+1) ∣ q ∧
      (u.b:ℤ)^(u.y*r+1) ∣ p+q ∧ (u.c:ℤ)^(u.z*r+1) ∣ p-q ∧
      |(p:ℚ)| ≤ 2^20 * pCost A m k ^r ∧ |(q:ℚ)| ≤ 2^20 * qCost A D m k ^r := by
  obtain ⟨_,_,ha,h2,h3,h7,hx,hy,hz,_⟩ := hu
  have hA : A*r = i+j+D*r := by rw [ha,add_mul _ D,he]
  have hex := congrArg (· * r) hx
  simp only [add_mul,mul_assoc] at hex he
  have hl : u.x*r+1 ≤ E := by omega
  obtain ⟨hd7,hd9⟩ := endpoints hD hA hs
  rw [h2,h3,h7,hy,hz]
  norm_num only [Nat.cast_ofNat]
  rw [show (9:ℤ) = 3^2 by decide,← pow_mul] at hd9
  rw [mul_assoc 2 (m+k) r,add_mul]
  have he' : i+j = (m+k)*r := by rw [add_mul,he]
  refine ⟨_,_,hn,dvd_mul_of_dvd_left (pow_dvd_pow _ hl) _,
    (pow_dvd_pow _ (by omega)).trans hd9, (pow_dvd_pow _ (by omega)).trans hd7,
    pHeight hD hA he' hi',qHeight hD hA he' hi' hi hs⟩

private theorem approx8 {u : CostRow} {A D m k : ℕ} (h : evenCheck u A D m k) :
    approximants u (pCost A m k) (qCost A D m k) := by
  intro r hr c d hd
  have hD : 1 ≤ D*r := Nat.mul_pos h.1 hr
  have hk : 1 ≤ k*r := Nat.mul_pos h.2.1 hr
  have ha : A*r = m*r+k*r+D*r := by rw [h.2.2.1,add_mul,add_mul]
  have hex := congrArg (· * r) h.2.2.2.2.2.2.1
  simp only [add_mul,mul_assoc] at hex
  have hz := nonzero (A:=A*r) (m:=m*r) (k:=k*r-1) (E:=u.x*r+3)
    (c:=c) hD (by omega) (by omega) hd
  rcases hz with hz|hz
  · exact evenForms h hD le_rfl (by omega) (by rw [add_mul]; omega) (by omega) hz
  · exact evenForms h hD (by omega) le_rfl (by rw [add_mul]; omega) (by omega) hz

theorem ready8 {u : CostRow} {A D m k : ℕ} (hv : u.valid) (hu : evenCheck u A D m k) :
    u.ready := by
  have hp := hu.2.2.2.2.2.2.2.2.2.1
  have hq := hu.2.2.2.2.2.2.2.2.2.2
  rw [← mul_assoc,← mul_assoc,mul_comm u.J] at hp
  rw [mul_comm u.J] at hq
  refine ready_of_approximants hv.2.1 (by unfold pCost; positivity)
    (by unfold qCost; positivity) ?_ ?_ (approx8 hu)
  · rw [pCost,div_pow,div_pow]
    field_simp
    exact_mod_cast hp
  · rw [qCost,div_pow,div_pow,div_pow]
    field_simp
    exact_mod_cast hq

end Erdos699.Peaks.Eight.AP
