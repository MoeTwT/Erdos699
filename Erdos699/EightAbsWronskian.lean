module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# A high order zero cannot survive two eliminations

For small integer polynomials, taking the first nonzero coefficient bounds the
order of a zero at a large integer.  A two-column Wronskian eliminates the
highest power of the second parameter while losing at most one order.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Polynomial

set_option maxHeartbeats 1000000

namespace AbsWronskian

private noncomputable def wr (f g : ℤ[X]) : ℤ[X] :=
  derivative f * g - f * derivative g

private theorem share {x : ℤ} {k : ℕ} {f g : ℤ[X]} (hf : f ≠ 0)
    (h : (X - C x)^k ∣ f) (hw : wr f g = 0) : (X - C x)^k ∣ g := by
  induction k generalizing f g with
  | zero => simp
  | succ k ih =>
    have hx := X_sub_C_ne_zero x
    have hf' : X - C x ∣ f := (dvd_pow_self _ (Nat.succ_ne_zero k)).trans h
    have hg' : X - C x ∣ g := by
      apply dvd_iff_isRoot.mpr
      apply isRoot_of_isRoot_of_dvd_derivative_mul hf _ (dvd_iff_isRoot.mp hf')
      exact ⟨derivative g, sub_eq_zero.mp hw⟩
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := hg'
    rw [pow_succ', mul_assoc] at hu
    rw [hu] at hf hw
    rw [hv] at hw ⊢
    have hp : wr ((X - C x) * ((X - C x)^k * u)) ((X - C x) * v) =
        (X - C x)^2 * wr ((X - C x)^k * u) v := by
      unfold wr
      rw [derivative_mul, derivative_mul (f := X - C x) (g := v)]
      ring
    rw [hp] at hw
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (right_ne_zero_of_mul hf) (dvd_mul_right _ _)
      ((mul_eq_zero.mp hw).resolve_left (pow_ne_zero 2 hx)))

private theorem keep {x : ℤ} {k : ℕ} {f g : ℤ[X]} (h : (X - C x)^k ∣ f) :
    (X - C x)^(k-1) ∣ wr f g :=
  dvd_sub ((pow_sub_one_dvd_derivative_of_pow_dvd h).mul_right _)
    (((pow_dvd_pow (X - C x) (Nat.sub_le k 1)).trans h).mul_right _)

private theorem cancel (f g : ℤ[X]) (m : ℤ) :
    wr (f + C m * g) g = wr f g := by
  unfold wr
  rw [map_add, derivative_C_mul]
  ring

private theorem linear (f g h : ℤ[X]) (m : ℤ) :
    wr (f + C m * g) h = wr f h + C m * wr g h := by
  unfold wr
  rw [map_add, derivative_C_mul]
  ring

private structure Bound (H : ℕ) (f : ℤ[X]) : Prop where
  deg : f.natDegree ≤ H
  coeff : ∀ i, (f.coeff i).natAbs ≤ H

private theorem Bound.term {H : ℕ} {f g : ℤ[X]} (hH : 2 ≤ H)
    (hf : Bound H f) (hg : Bound H g) :
    (derivative f * g).natDegree ≤ H+H ∧
    ∀ i, ((derivative f * g).coeff i).natAbs ≤ H^6 := by
  have hdeg := natDegree_mul_le (p := derivative f) (q := g)
  have hdeg' : (derivative f * g).natDegree ≤ H+H :=
    hdeg.trans (Nat.add_le_add ((natDegree_derivative_le _).trans
      ((Nat.sub_le _ _).trans hf.deg)) hg.deg)
  refine ⟨hdeg', fun i => ?_⟩
  by_cases hi : i ≤ H+H
  · have hpow : H+H+1 ≤ H^3 := by
      have h1 : H+H ≤ H^2 := by
        rw [sq, ← two_mul]
        exact Nat.mul_le_mul_right H hH
      have h2 : H^2 + H^2 ≤ H^3 := by
        rw [← two_mul, pow_succ' H 2]
        exact Nat.mul_le_mul_right _ hH
      omega
    have hc : ∀ j, ((derivative f).coeff j).natAbs ≤ H*H := by
      intro j
      rw [coeff_derivative]
      by_cases hj : j+1 ≤ H
      · rw [Int.natAbs_mul, ← Nat.cast_succ, Int.natAbs_natCast]
        exact Nat.mul_le_mul (hf.coeff _) hj
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf.deg (Nat.lt_of_not_ge hj))]
        simp
    rw [coeff_mul]
    refine (Int.natAbs_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (H*H*H) ?_).trans ?_
    · intro t _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hc _) (hg.coeff _)
    · rw [Finset.Nat.card_antidiagonal, smul_eq_mul]
      calc
        (i+1)*(H*H*H) ≤ H^3*(H*H*H) := Nat.mul_le_mul_right _ (by omega)
        _ = H^6 := by ring
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg' (Nat.lt_of_not_ge hi))]
    simp

private theorem Bound.wr_bound {H : ℕ} {f g : ℤ[X]} (hH : 2 ≤ H)
    (hf : Bound H f) (hg : Bound H g) : Bound (H^7) (wr f g) := by
  obtain ⟨da,ha⟩ := Bound.term hH hf hg
  obtain ⟨db,hb⟩ := Bound.term hH hg hf
  unfold wr
  rw [mul_comm f]
  constructor
  · refine natDegree_sub_le _ _ |>.trans ((max_le da db).trans ?_)
    have h2 : H+H ≤ H^2 := by rw [sq, ← two_mul]; exact Nat.mul_le_mul_right H hH
    exact h2.trans (Nat.pow_le_pow_right (by omega) (by decide))
  · intro i
    rw [coeff_sub]
    refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (ha i) (hb i)).trans ?_)
    rw [← two_mul, pow_succ' H 6]
    exact Nat.mul_le_mul_right _ hH

private theorem Bound.small {n H k : ℕ} {f : ℤ[X]} (hn : 0 < n) (h : H < n^k)
    (hf : Bound H f) (hd : (X - C (n:ℤ))^k ∣ f) : f = 0 := by
  by_contra hne
  have ht : ((X - C (n:ℤ))^k).trailingCoeff = (-(n:ℤ))^k := by
    have hv : ((X - C (n:ℤ))^k).coeff 0 = (-(n:ℤ))^k := by
      simp [coeff_zero_eq_eval_zero]
    have hv' : (-(n:ℤ))^k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hn.ne'))
    exact (trailingCoeff_eq_coeff_zero (hv.trans_ne hv')).trans hv
  have hre : n^k ≤ f.trailingCoeff.natAbs := by
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr (trailingCoeff_ne_zero.mpr hne))
    obtain ⟨q,hq⟩ := hd
    rw [hq, trailingCoeff_mul, ht, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
      Int.natAbs_natCast]
    exact dvd_mul_right _ _
  exact (not_lt_of_ge (hre.trans (hf.coeff f.natTrailingDegree))) h

private theorem linear_impossible {n m H k : ℕ} {p q : ℤ[X]} (hn : 0 < n)
    (hH : 2 ≤ H) (hs : H^7 < n^(k-1)) (hp : Bound H p) (hq : Bound H q)
    (h : p + C (m:ℤ) * q ≠ 0)
    (hd : (X - C (n:ℤ))^k ∣ p + C (m:ℤ) * q) : False := by
  have hh : H < n^k :=
    lt_of_le_of_lt (Nat.le_self_pow (by decide : 7 ≠ 0) _)
      (lt_of_lt_of_le hs (Nat.pow_le_pow_right hn (Nat.sub_le k 1)))
  have hw := keep (g := q) hd
  rw [cancel] at hw
  have hw0 := Bound.small hn hs (Bound.wr_bound hH hp hq) hw
  rw [← cancel p q (m:ℤ)] at hw0
  have hq0 := Bound.small hn hh hq (share h hd hw0)
  rw [hq0, mul_zero, add_zero] at hd h
  exact h (Bound.small hn hh hp hd)

private theorem split_zero {m H : ℕ} {p q : ℤ[X]} (hm : H < m)
    (hp : Bound H p) (he : p + C (m:ℤ) * q = 0) : p = 0 ∧ q = 0 := by
  have hp0 : p = 0 := by
    ext i
    rw [coeff_zero]
    by_contra hi
    have hv := congrArg (fun z : ℤ[X] => z.coeff i) he
    simp only [coeff_add, coeff_C_mul, coeff_zero] at hv
    have hd : (m:ℤ) ∣ p.coeff i := ⟨-q.coeff i, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hv⟩
    have hm' := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_natCast] at hm'
    exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hi) hm')) ((hp.coeff i).trans_lt hm)
  rw [hp0, zero_add] at he
  exact ⟨hp0, (mul_eq_zero.mp he).resolve_left
    (C_ne_zero.mpr (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < m))))⟩

private theorem quadratic_impossible {r n m H : ℕ} {A B D : ℤ[X]} (hn : 0 < n)
    (hH : 2 ≤ H) (hm : H < m) (hs : (H^7)^7 < n^(r-1-1))
    (ha : Bound H A) (hb : Bound H B) (hc : Bound H D)
    (hne : A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0)
    (hd : (X - C (n:ℤ))^r ∣ A + C (m:ℤ) * B + C (m:ℤ)^2 * D) : False := by
  have hm0 : A + C (m:ℤ) * B + C (m:ℤ)^2 * D ≠ 0 := by
    intro he
    have hh : A + C (m:ℤ) * (B + C (m:ℤ) * D) = 0 := by
      rw [mul_add, ← mul_assoc, ← sq, ← add_assoc]
      exact he
    obtain ⟨h0,h1⟩ := split_zero hm ha hh
    obtain ⟨h2,h3⟩ := split_zero hm hb h1
    exact hne.elim (· h0) (fun h => h.elim (· h2) (· h3))
  have hh : H ≤ H^7 := Nat.le_self_pow (by decide) _
  have hh' : H^7 < n^(r-1) :=
    lt_of_le_of_lt (Nat.le_self_pow (by decide : 7 ≠ 0) _)
      (lt_of_lt_of_le hs (Nat.pow_le_pow_right hn (Nat.sub_le _ _)))
  have hs' : H < n^r := lt_of_le_of_lt hh
    (lt_of_lt_of_le hh' (Nat.pow_le_pow_right hn (Nat.sub_le r 1)))
  by_cases hc0 : D = 0
  · rw [hc0, mul_zero, add_zero] at hm0 hd
    exact linear_impossible hn hH hh' ha hb hm0 hd
  have hp : wr (A + C (m:ℤ) * B + C (m:ℤ)^2 * D) D ≠ 0 :=
    fun h => hc0 (Bound.small hn hs' hc (share hm0 hd h))
  have hk := keep (g := D) hd
  rw [← map_pow, cancel, linear] at hp hk
  exact linear_impossible hn (hH.trans hh) hs (Bound.wr_bound hH ha hc)
    (Bound.wr_bound hH hb hc) hp hk

end AbsWronskian

open AbsWronskian in
private theorem wronskian_of_scale {r n m e : ℕ} (he : 100000000 ≤ e) (hr : 397 ≤ r) (hn : 2^e ≤ n)
    (hm : n^(r-(3+min 1 (r/510))) ≤ m) {A B D : ℤ[X]}
    (hA : A.natDegree ≤ (2*r+28*r/83-(2+min 1 (r/510)))) (hB : B.natDegree ≤ (r+28*r/83)) (hC : D.natDegree ≤ (28*r/83+(2+min 1 (r/510))))
    (ha : ∀ i, (A.coeff i).natAbs ≤ 2^(4000*r))
    (hb : ∀ i, (B.coeff i).natAbs ≤ 2^(4000*r))
    (hc : ∀ i, (D.coeff i).natAbs ≤ 2^(4000*r))
    (hne : A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0)
    (hdiv : (X - C (n:ℤ))^((r/510+3)) ∣ A + C (m:ℤ) * B + C (m:ℤ)^2 * D) : False := by
  have hn0 : 0 < n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
  have hH : 4000*r < 2^(4000*r) := Nat.lt_two_pow_self
  have hm' : 2^(4000*r) < m := by
    refine lt_of_lt_of_le ?_ ((Nat.pow_le_pow_left hn (r-(3+min 1 (r/510)))).trans hm)
    rw [← pow_mul]
    exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ))
      (lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ he))
  have hs : ((2^(4000*r))^7)^7 < n^((r/510+3)-1-1) := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hn ((r/510+3)-1-1))
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ))
      (lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ he))
  exact quadratic_impossible hn0 (by omega) hm' hs ⟨by omega, ha⟩ ⟨by omega, hb⟩
    ⟨by omega, hc⟩ hne hdiv

open AbsWronskian in
theorem wronskian_impossible {r n m : ℕ} (hr : 397 ≤ r) (hn : 2^100000000 ≤ n)
    (hm : n^(r-(3+min 1 (r/510))) ≤ m) {A B D : ℤ[X]}
    (hA : A.natDegree ≤ (2*r+28*r/83-(2+min 1 (r/510)))) (hB : B.natDegree ≤ (r+28*r/83)) (hC : D.natDegree ≤ (28*r/83+(2+min 1 (r/510))))
    (ha : ∀ i, (A.coeff i).natAbs ≤ 2^(4000*r))
    (hb : ∀ i, (B.coeff i).natAbs ≤ 2^(4000*r))
    (hc : ∀ i, (D.coeff i).natAbs ≤ 2^(4000*r))
    (hne : A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0)
    (hdiv : (X - C (n:ℤ))^((r/510+3)) ∣ A + C (m:ℤ) * B + C (m:ℤ)^2 * D) : False := by
  exact wronskian_of_scale le_rfl hr hn hm hA hB hC ha hb hc hne hdiv

end Erdos699.Peaks.Eight
