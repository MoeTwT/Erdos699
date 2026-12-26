module

public import Erdos699.EightAPScale
public import Erdos699.EightAPOddForms
public import Erdos699.EightAPOddDet

/-!
# Cost comparisons for the odd seeds
-/

@[expose] public section
noncomputable section

namespace Erdos699.Peaks.Eight.AP
open Erdos699.Seven.Four

def oddCheck (s : OddSeed) (u : CostRow) (Y A D m k : ℕ) : Prop :=
  1 ≤ D ∧ 1 ≤ k ∧ A = m+k+D ∧ s.good ∧ 0 < s.t ∧ (Y:ℤ) = s.y^2 ∧ 1 < Y ∧ Y ≤ 100000 ∧
  u.a = s.a ∧ u.b = s.b ∧ u.c = 2 ∧
  u.x = s.e*(2*(A-k)) ∧ u.y = s.f*(m+k) ∧ u.z = s.g*(m+k) ∧
  u.H * (7^A * (5*Y)^m * (Y+1)^(m+k)) ≤ u.J * (5^A * 2^m * Y^(m+k)) ∧
  Y^A * 10^D * 10^k * (Y+1)^(m+k) ≤ u.J * (3^D * 7^k * Y^(m+k))

instance (s : OddSeed) (u : CostRow) (Y A D m k : ℕ) : Decidable (oddCheck s u Y A D m k) := by
  unfold oddCheck
  infer_instance

private def pCost (Y A m k : ℕ) : ℚ :=
  (7/5:ℚ)^A * (5*Y/2)^m * (((Y:ℚ)+1)/Y)^(m+k)

private def qCost (Y A D m k : ℕ) : ℚ :=
  (Y:ℚ)^A * (10/3:ℚ)^D * (10/7)^k * (((Y:ℚ)+1)/Y)^(m+k)

private theorem pHeight {Y A D m k i j r : ℕ} (hY : (1:ℚ) < Y) (hB : (Y:ℚ) ≤ 100000)
    (hA : A*r = i+j+D*r) (he : i+j = (m+k)*r) (hi : i ≤ m*r+1) :
    |(F (half (A*r)) (-half (D*r)) i).eval (((Y:ℚ)-1)/4)| ≤ 2^20 * pCost Y A m k ^ r := by
  have hy : (0:ℚ) < Y := by linarith
  have hp := positive_height hA hY
  rw [show 1+1/(Y:ℚ) = (Y+1)/Y by field_simp,he] at hp
  refine hp.trans ?_
  refine le_trans ?_ (scaled_left (Y:=5*(Y:ℚ)/2) (Z:=(Y+1)/Y) (by linarith) (by positivity) hi
    (by linarith))
  rw [show 5*(Y:ℚ)/2 = 5/2*Y by ring,mul_pow]
  exact le_of_eq (by ring)

private theorem qHeight {Y A D m k i j r : ℕ} {y : ℚ}
    (hY : (1:ℚ) < Y) (hB : (Y:ℚ) ≤ 100000) (hy : (Y:ℚ) = y^2)
    (hD : 1 ≤ D*r) (hA : A*r = i+j+D*r) (he : i+j = (m+k)*r) (hi : m*r ≤ i) :
    |y^(2*(A*r-j)+1) * (F (-half (D*r)) (half (A*r)) j).eval (((Y:ℚ)-1)/4)| ≤
      2^20 * qCost Y A D m k ^ r := by
  have hy0 : (0:ℚ) < Y := by linarith
  have hq := negative_height hD hA hY
  rw [show 1+1/(Y:ℚ) = (Y+1)/Y by field_simp,he] at hq
  rw [abs_mul,abs_pow]
  refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ |y|^(2*(A*r-j)+1))).trans ?_
  have hj : j ≤ k*r := by rw [add_mul] at he; omega
  have hb : |y| ≤ 2^20 := by rw [abs_le]; constructor <;> nlinarith
  have ht : |y|^(2*(A*r-j)+1) * (Y:ℚ)^j = |y| * (Y:ℚ)^(A*r) := by
    rw [pow_succ',pow_mul,sq_abs,← hy,mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : j ≤ A*r)]
  calc
    _ = (|y|^(2*(A*r-j)+1) * (Y:ℚ)^j) * (10/3:ℚ)^(D*r) * (10/7)^j *
        (((Y:ℚ)+1)/Y)^((m+k)*r) := by ring
    _ ≤ (2^20 * (Y:ℚ)^(A*r)) * (10/3:ℚ)^(D*r) * (10/7)^(k*r) *
        (((Y:ℚ)+1)/Y)^((m+k)*r) := by
      rw [ht]
      gcongr; norm_num
    _ = _ := by
      rw [qCost,mul_pow,mul_pow,mul_pow,pow_mul _ A,pow_mul _ D,pow_mul _ k,pow_mul _ (m+k)]
      ring

private theorem oddForms {s : OddSeed} {u : CostRow} {Y A D m k i j r : ℕ} {c d : ℤ}
    (hu : oddCheck s u Y A D m k) (hD : 1 ≤ D*r) (hi : m*r ≤ i)
    (hi' : i ≤ m*r+1) (he : i+j = (m+k)*r)
    (hn : (d:ℚ) * ((s.y:ℚ)^(2*(A*r-j)+1) *
      (F (-half (D*r)) (half (A*r)) j).eval (s.t:ℚ)) -
      c * (F (half (A*r)) (-half (D*r)) i).eval (s.t:ℚ) ≠ 0) :
    ∃ p q : ℤ, d*q-c*p ≠ 0 ∧ (u.a:ℤ)^(u.x*r+1) ∣ q ∧
      (u.b:ℤ)^(u.y*r+1) ∣ p+q ∧ (u.c:ℤ)^(u.z*r+1) ∣ p-q ∧
      |(p:ℚ)| ≤ 2^20 * pCost Y A m k ^r ∧ |(q:ℚ)| ≤ 2^20 * qCost Y A D m k ^r := by
  obtain ⟨_,_,ha,hs,_,hy,hY,hB,h2,h3,h7,hx,hy',hz,_⟩ := hu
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
    exact pHeight hY' hB' hA he hi'
  · rw [hq,ht]
    exact qHeight hY' hB' hyy hD hA he hi

private theorem approxOdd {s : OddSeed} {u : CostRow} {Y A D m k : ℕ}
    (h : oddCheck s u Y A D m k) : approximants u (pCost Y A m k) (qCost Y A D m k) := by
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

theorem readyOdd {s : OddSeed} {u : CostRow} {Y A D m k : ℕ}
    (hv : u.valid) (hu : oddCheck s u Y A D m k) : u.ready := by
  have approx := approxOdd hu
  obtain ⟨_,_,_,_,_,_,hY,_,_,_,_,_,_,_,hp,hq⟩ := hu
  have hy : (0:ℚ) < Y := by exact_mod_cast (by omega : 0 < Y)
  rw [← mul_assoc,← mul_assoc,mul_comm u.J] at hp
  rw [mul_comm u.J] at hq
  refine ready_of_approximants hv.2.1 (by unfold pCost; positivity)
    (by unfold qCost; positivity) ?_ ?_ approx
  · rw [pCost,div_pow,div_pow,div_pow]
    field_simp
    exact_mod_cast hp
  · rw [qCost,div_pow,div_pow,div_pow]
    field_simp
    exact_mod_cast hq

theorem ready49 {u : CostRow} {A D m k : ℕ} (hv : u.valid)
    (hu : oddCheck ⟨600,49,7,5,2,2,3⟩ u 2401 A D m k) : u.ready := readyOdd hv hu

end Erdos699.Peaks.Eight.AP
