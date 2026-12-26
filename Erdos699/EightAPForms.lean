module

public import Erdos699.SevenFourDet
public import Erdos699.SevenFourHeight
public import Mathlib.Algebra.Prime.Lemmas
public import Mathlib.Data.Nat.Prime.Int

/-!
# Half-integral forms evaluated at 64

After substituting `1 + 4T = (1 + X)^2`, evaluation at `X = 7`
and `X = -9` uses the same two integral polynomials. The power of
`1 + X` between them is odd, so their two signs give separate moduli.
-/

@[expose] public section
noncomputable section

namespace Erdos699.Peaks.Eight.AP
open Finset Polynomial Erdos699.Seven.Four

abbrev IntBin (a : ℚ) := ∀ i : ℕ, ∃ z : ℤ, (z : ℚ) = Ring.choose a i * 4^i

theorem neg_choice {D : ℕ} (hD : 1 ≤ D) (j : ℕ) :
    Ring.choose (-half D) j = Ring.choose (half (D+j-1)) j ∨
      Ring.choose (-half D) j = -Ring.choose (half (D+j-1)) j := by
  rw [Ring.choose_neg, show half D + (j:ℚ) - 1 = half (D+j-1) by
    unfold half; rw [Nat.cast_sub (by omega : 1 ≤ D+j)]; push_cast; ring]
  rcases Int.units_eq_one_or (Int.negOnePow j) with h | h <;> simp [h]

theorem neg_int {D : ℕ} (hD : 1 ≤ D) : IntBin (-half D) := by
  intro i
  obtain ⟨z,hz⟩ := half_int (D+i-1) i
  rcases neg_choice hD i with h|h
  · exact ⟨z,by rw [h,hz]⟩
  · exact ⟨-z,by rw [h,Int.cast_neg,hz,neg_mul]⟩

theorem neg_ne {D : ℕ} (hD : 1 ≤ D) (j : ℕ) : Ring.choose (-half D) j ≠ 0 := by
  rcases neg_choice hD j with h|h <;> rw [h] <;> simp [half_ne]

private def sub : ℚ[X] := C (1/4 : ℚ) * ((1+X)^2-1)

private theorem line_sub : line.comp sub = (1+X)^2 := by
  rw [line,add_comp,one_comp,mul_comp,C_comp,X_comp,sub,← mul_assoc,← C_mul]
  norm_num

private theorem sub_dvd {p : ℚ[X]} {l : ℕ} (h : X^l ∣ p) : X^l ∣ p.comp sub := by
  obtain ⟨r,rfl⟩ := h
  rw [mul_comp,pow_comp,X_comp]
  have hd : X ∣ sub := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    norm_num [sub]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _

private theorem half_sub {u : ℕ} (hu : 0 < u) (D : ℕ) :
    X^u ∣ (H u (half D)).comp sub - (1+X)^(2*D+1) := by
  let d := 2*D+1
  let v := u+d+1
  have hd : X^u ∣ H u (half D) * H u (half D) - H v (d : ℚ) := by
    rw [X_pow_dvd_iff]
    intro j hj
    have he : half D + half D = (d:ℚ) := by unfold d half; push_cast; ring
    rw [coeff_sub,coeff_H_mul hj,coeff_H (by unfold v; omega : j < v),he,sub_self]
  have ht := sub_dvd hd
  rw [sub_comp,mul_comp,H_nat (by unfold v; omega : d < v),pow_comp,line_sub,
    ← pow_mul,Nat.mul_comm 2 d,pow_mul,← pow_two, sq_sub_sq] at ht
  have hn : ¬ X ∣ (H u (half D)).comp sub + (1+X)^d := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_add,eval_comp,
      show eval 0 sub = 0 by norm_num [sub],← coeff_zero_eq_eval_zero,coeff_H hu]
    norm_num
  exact prime_X.pow_dvd_of_dvd_mul_left _ hn ht

def integralPoly {a b : ℚ} (ha : IntBin a) (hb : IntBin b) (m : ℕ) : ℤ[X] :=
  ∑ i ∈ range (m+1), C ((ha i).choose * (hb (m-i)).choose) * ((1+X)^2)^i

private theorem image {a b : ℚ} (ha : IntBin a) (hb : IntBin b) (m : ℕ) :
    (integralPoly ha hb m).map (Int.castRingHom ℚ) =
      C (4^m) * (F a b m).comp sub := by
  rw [integralPoly, Polynomial.map_sum, F, Polynomial.sum_comp, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hl : i ≤ m := by have := mem_range.mp hi; omega
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_pow,
    Polynomial.map_add,Polynomial.map_one,Polynomial.map_X,mul_comp,C_comp,pow_comp,line_sub]
  simp only [Int.coe_castRingHom,Int.cast_mul,(ha i).choose_spec,(hb (m-i)).choose_spec]
  rw [← mul_assoc (C _),← C_mul]
  congr 2
  calc
    _ = 4^i * 4^(m-i) * (Ring.choose a i * Ring.choose b (m-i)) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hl]

def form {a b : ℚ} (ha : IntBin a) (hb : IntBin b) (m : ℕ) : ℤ :=
  (integralPoly ha hb m).eval 7

theorem form_eq {a b : ℚ} (ha : IntBin a) (hb : IntBin b) (m : ℕ) :
    (form ha hb m : ℚ) = 4^m * (F a b m).eval (63/4) := by
  change (Int.castRingHom ℚ) ((integralPoly ha hb m).eval 7) = _
  rw [← eval_map_apply,image,eval_mul,eval_C,eval_comp]
  norm_num [sub]

private theorem even_eval {a b : ℚ} (ha : IntBin a) (hb : IntBin b) (m : ℕ) :
    (integralPoly ha hb m).eval (-9) = form ha hb m := by
  simp only [form,integralPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X]
  norm_num

private theorem integral_order {A D m k : ℕ} (hD : 1 ≤ D)
    (he : A = m+k+D) :
    (X : ℤ[X])^(m+k+1) ∣
      C (4^k) * integralPoly (half_int A) (neg_int hD) m -
      C (4^m) * (1+X)^(2*(A-k)+1) * integralPoly (neg_int hD) (half_int A) k := by
  have hab : half A + -half D = ((m+k : ℕ) : ℚ) := by
    unfold half
    rw [he]
    push_cast
    ring
  have ht := sub_dvd (match_order (u:=m+k+1) hab (by omega))
  have hh := half_sub (by omega : 0 < m+k+1) (A-k)
  rw [sub_comp,mul_comp,show half A - k = half (A-k) by
    unfold half; rw [Nat.cast_sub (by omega : k ≤ A)]; ring] at ht
  have hs := dvd_add ht (dvd_mul_of_dvd_left hh ((F (-half D) (half A) k).comp sub))
  have hm := dvd_mul_of_dvd_right hs (C (4^m : ℚ) * C (4^k : ℚ))
  suffices ∀ p : ℤ[X], (X : ℚ[X])^(m+k+1) ∣ p.map (Int.castRingHom ℚ) →
      (X : ℤ[X])^(m+k+1) ∣ p by
    apply this
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,image,
      Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
      Polynomial.map_add,Polynomial.map_one,Polynomial.map_X,image]
    simp only [Int.coe_castRingHom,Int.cast_pow,Int.cast_ofNat]
    convert hm using 1
    ring
  intro p hp
  rw [X_pow_dvd_iff] at hp ⊢
  intro i hi
  have h := hp i hi
  simpa only [coeff_map,Int.coe_castRingHom,Int.cast_eq_zero] using h

theorem scale_eq {A m k E : ℕ} (h : 2*k+E = 2*m+3*(2*(A-k)+1)) :
    (4:ℤ)^k * 2^E = 4^m * 8^(2*(A-k)+1) := by
  rw [show (4:ℤ)=2^2 by decide,show (8:ℤ)=2^3 by decide,
    ← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,h]

theorem endpoints {A D m k E : ℕ} (hD : 1 ≤ D) (he : A = m+k+D)
    (hs : 2*k+E = 2*m+3*(2*(A-k)+1)) :
    let p := form (half_int A) (neg_int hD) m
    let q := 2^E * form (neg_int hD) (half_int A) k
    (7:ℤ)^(m+k+1) ∣ p - q ∧ (9:ℤ)^(m+k+1) ∣ p + q := by
  let p := form (half_int A) (neg_int hD) m
  let r := form (neg_int hD) (half_int A) k
  have h7 := Polynomial.eval_dvd (x:=(7:ℤ)) (integral_order hD he)
  have h9 := Polynomial.eval_dvd (x:=(-9:ℤ)) (integral_order hD he)
  simp only [eval_pow,eval_X,eval_sub,eval_mul,eval_C,eval_add,eval_one,
    show (1:ℤ)+7=8 by decide,← scale_eq hs] at h7
  simp only [eval_pow,eval_X,eval_sub,eval_mul,eval_C,eval_add,eval_one,even_eval,
    show (1:ℤ)+ -9 = -8 by decide] at h9
  rw [Odd.neg_pow (show Odd (2*(A-k)+1) from ⟨A-k,by omega⟩),mul_neg,← scale_eq hs] at h9
  change (7:ℤ)^(m+k+1) ∣ 4^k * p - 4^k * 2^E * r at h7
  change (-9:ℤ)^(m+k+1) ∣ 4^k * p - -(4^k * 2^E) * r at h9
  rw [mul_assoc,← mul_sub] at h7
  rw [neg_mul,sub_neg_eq_add,mul_assoc,← mul_add,neg_pow] at h9
  have hp : Prime (7:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
  have ht : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  refine ⟨hp.pow_dvd_of_dvd_mul_left _ (fun h => (by decide : ¬(7:ℤ) ∣ 4) (hp.dvd_of_dvd_pow h)) h7,?_⟩
  have hf := dvd_trans (dvd_mul_left ((9:ℤ)^(m+k+1)) ((-1:ℤ)^(m+k+1))) h9
  rw [show (9:ℤ) = 3^2 by decide, ← pow_mul] at hf ⊢
  exact ht.pow_dvd_of_dvd_mul_left _ (fun h => (by decide : ¬(3:ℤ) ∣ 4) (ht.dvd_of_dvd_pow h)) hf

end Erdos699.Peaks.Eight.AP
