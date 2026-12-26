module

public import Erdos699.EightAPHeight
public import Erdos699.EightAPDet

/-!
# A small nonzero linear form for three positions in arithmetic progression

The two adjacent approximants use the same total order `60r`.
Their index shifts cost only the factors 512 and 16 in the upper bounds.
-/

@[expose] public section
noncomputable section

namespace Erdos699.Peaks.Eight.AP
open Erdos699.Seven.Four
set_option exponentiation.threshold 10000

def mass : ℕ := 2^190 * 3^120 * 7^60

private def price : ℚ := 2^547 * (65/64)^60

private theorem price_lt {r : ℕ} (hr : 40 ≤ r) :
    624 * price^r < (mass:ℚ)^r := by
  have h : price ≤ (5/6:ℚ) * mass := by norm_num [price,mass]
  have ha : 624 * (5/6:ℚ)^r < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 5/6) (by norm_num) hr) (by norm_num)) ?_
    norm_num
  have hm : 0 < (mass:ℚ)^r := by unfold mass; positivity
  calc
    _ ≤ 624 * ((5/6:ℚ) * mass)^r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold price; positivity) h _) (by norm_num)
    _ = (624 * (5/6:ℚ)^r) * (mass:ℚ)^r := by rw [mul_pow,mul_assoc]
    _ < _ := mul_lt_of_lt_one_left hm ha

private theorem small {n r : ℕ} {p q c d : ℤ}
    (hr : 40 ≤ r) (hn : n < 2^(296*r)) (hc : c.natAbs ≤ n) (hd : d.natAbs ≤ 7)
    (hp : |(p:ℚ)| ≤ 2^(251*r+9) * (65/64)^(60*r))
    (hq : |(q:ℚ)| ≤ 2^(547*r+4) * (65/64)^(60*r)) :
    (d*q - c*p).natAbs < mass^r := by
  have hcp : (c.natAbs:ℚ) * p.natAbs ≤ 512 * price^r := by
    rw [show (p.natAbs:ℚ)=|(p:ℚ)| by rw [Nat.cast_natAbs,Int.cast_abs]]
    refine le_trans (mul_le_mul (show (c.natAbs:ℚ) ≤ 2^(296*r) by exact_mod_cast hc.trans hn.le)
      hp (abs_nonneg _) (by positivity)) ?_
    rw [← mul_assoc,← pow_add,show 296*r+(251*r+9)=9+547*r by omega,pow_add _ 9,
      price,mul_pow,pow_mul _ 547,pow_mul _ 60]
    norm_num [mul_assoc]
  have hdq : (d.natAbs:ℚ) * q.natAbs ≤ 112 * price^r := by
    rw [show (q.natAbs:ℚ)=|(q:ℚ)| by rw [Nat.cast_natAbs,Int.cast_abs]]
    refine le_trans (mul_le_mul (show (d.natAbs:ℚ) ≤ 7 by exact_mod_cast hd)
      hq (abs_nonneg _) (by positivity)) ?_
    rw [show 547*r+4=4+547*r by omega,pow_add _ 4,price,mul_pow,pow_mul _ 547,pow_mul _ 60]
    norm_num
    linarith
  have ht : (d.natAbs:ℚ)*q.natAbs + (c.natAbs:ℚ)*p.natAbs < (mass:ℚ)^r :=
    lt_of_le_of_lt (by linarith : _ ≤ 624 * price^r) (price_lt hr)
  rw [sub_eq_add_neg]
  refine (Int.natAbs_add_le _ _).trans_lt ?_
  rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul]
  exact_mod_cast ht

private theorem forms {r m k E : ℕ} {c d : ℤ} (hr : 1 ≤ 15*r)
    (hx : m = 22*r ∨ m = 22*r+1) (he : m+k = 60*r)
    (hs : 2*k+E = 2*m+3*(2*(75*r-k)+1))
    (hn : d * (2^E * form (neg_int hr) (half_int (75*r)) k) -
      c * form (half_int (75*r)) (neg_int hr) m ≠ 0) :
    ∃ p q : ℤ, d*q-c*p ≠ 0 ∧ (2:ℤ)^(190*r) ∣ q ∧
      (3:ℤ)^(120*r) ∣ p+q ∧ (7:ℤ)^(60*r) ∣ p-q ∧
      |(p:ℚ)| ≤ 2^(251*r+9) * (65/64)^(60*r) ∧
      |(q:ℚ)| ≤ 2^(547*r+4) * (65/64)^(60*r) := by
  have hA : 75*r = m+k+15*r := by omega
  obtain ⟨h7,h9⟩ := endpoints hr hA hs
  refine ⟨_,_,hn, dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _,?_,?_,?_,?_⟩
  · rw [show (9:ℤ) = 3^2 by decide,← pow_mul] at h9
    exact (pow_dvd_pow _ (by omega)).trans h9
  · exact (pow_dvd_pow _ (by omega)).trans h7
  · have h := form_height hr hA
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
  · have h := other_height hr hA hs
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))

theorem small_form {n r : ℕ} {c d : ℤ}
    (hr : 40 ≤ r) (hn : n < 2^(296*r)) (hc : c.natAbs ≤ n) (hd : d.natAbs ≤ 7)
    (hd0 : d ≠ 0) :
    ∃ p q : ℤ, d*q-c*p ≠ 0 ∧ (2:ℤ)^(190*r) ∣ q ∧
      (3:ℤ)^(120*r) ∣ p+q ∧ (7:ℤ)^(60*r) ∣ p-q ∧
      (d*q-c*p).natAbs < mass^r := by
  have ht : 1 ≤ 15*r := by omega
  have hz := nonzero (A:=75*r) (m:=22*r) (k:=38*r-1) (E:=190*r+3)
    (c:=c) ht (by omega) (by omega) hd0
  rcases hz with hz|hz
  · obtain ⟨p,q,h,h2,h3,h7,hp,hq⟩ := forms ht (Or.inl rfl) (by omega) (by omega) hz
    exact ⟨p,q,h,h2,h3,h7,small hr hn hc hd hp hq⟩
  · obtain ⟨p,q,h,h2,h3,h7,hp,hq⟩ := forms ht (Or.inr rfl) (by omega) (by omega) hz
    exact ⟨p,q,h,h2,h3,h7,small hr hn hc hd hp hq⟩

end Erdos699.Peaks.Eight.AP
