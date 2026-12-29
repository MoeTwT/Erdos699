module

public import Erdos699.EightHighEscape
import all Erdos699.EightQuintElimPower
import all Erdos699.EightQuintEscape

/-!
# Elimination with a larger auxiliary polynomial

At height at least 2^1100000000 the same rectangle as in
EightHighRect accommodates 54 million bits per auxiliary coefficient.
The degree bound remains twenty and the width is unchanged.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial
open Decic (rect rect_card mem_rect weighted_dependence)

set_option Elab.async false
set_option maxRecDepth 4000
set_option exponentiation.threshold 54000000
set_option maxHeartbeats 1800000

namespace LargeContact

def height : Index → ℕ
  | .inl (.inl _) => 4000
  | .inl (.inr _) => 54000000
  | .inr _ => 0

theorem bits {k : ℕ} (hk : k ≤ 20) :
    (1095000000 + 40) * (rect (HighContact.width + 1000) (1000+k)).card < ∑ i ∈ HighContact.basis k, (1095000000 - height i) := by
  simp only [HighContact.basis, sum_disjSum, height, sum_const, nsmul_eq_mul, Nat.cast_id, rect_card, card_range, HighContact.width_eq]
  omega

theorem height_le (i : Index) : height i ≤ 1095000000 := by
  rcases i with (e|e)|i <;> simp [height]

theorem column_height {A G : Biv} (ba : ∀ d, (A.coeff d).natAbs ≤ 2^4000)
    (bg : ∀ d, (G.coeff d).natAbs ≤ 2^54000000) (i : Index) (d : Exp2) :
    ((column A G i).coeff d).natAbs ≤ 2^(height i) := by
  have bound {P : Biv} {h : ℕ} (hp : ∀ e, (P.coeff e).natAbs ≤ 2^h) (e : Exp2) :
      ((monomial e 1 * P).coeff d).natAbs ≤ 2^h := by
    rw [coeff_monomial_mul']
    split
    · rw [one_mul]; exact hp _
    exact Nat.zero_le _
  rcases i with (e|e)|i
  · rw [height]; exact bound ba e
  · rw [height]; exact bound bg e
  rw [column, X_pow_eq_monomial, coeff_monomial, height, pow_zero]
  split <;> simp

theorem relation {A G : Biv} (da : A.totalDegree ≤ 20)
    (ba : ∀ d, (A.coeff d).natAbs ≤ 2^4000) (dg : G.totalDegree ≤ 1000)
    (bg : ∀ d, (G.coeff d).natAbs ≤ 2^54000000) :
    ∃ a : Index → ℤ, (∃ i ∈ HighContact.basis (A.degreeOf 1), a i ≠ 0) ∧
      (∀ i ∈ range HighContact.width, (last a i).natAbs ≤ 2^1095000000) ∧
      multiplier (rect HighContact.width 1000) (first a) * A +
      multiplier (rect HighContact.width (A.degreeOf 1)) (second a) * G + HighContact.remainder a = 0 := by
  have hk := (degreeOf_le_totalDegree A 1).trans da
  obtain ⟨a, ha, hb, hc⟩ := weighted_dependence (HighContact.basis (A.degreeOf 1))
    (rect (HighContact.width + 1000) (1000 + A.degreeOf 1)) (r := 1095000000) (b := 40) height
    (HighContact.count hk) (fun i _ => height_le i) (bits hk)
    (fun i e => (column A G i).coeff e) (fun i _ e _ => column_height ba bg i e)
  refine ⟨a, ha, fun i hi => hb (.inr i) (by simpa [HighContact.basis] using hi), ?_⟩
  rw [← HighContact.blocks]
  ext e
  rw [coeff_sum]
  simp only [coeff_C_mul]
  by_cases he : e ∈ rect (HighContact.width + 1000) (1000 + A.degreeOf 1)
  · exact hc e he
  apply sum_eq_zero
  intro i hi
  have hh : e ∉ (column A G i).support := fun h => he (HighContact.column_rect da dg i hi h)
  rw [notMem_support_iff.mp hh, mul_zero]

set_option exponentiation.threshold 1100000000 in
private theorem remainder_lt {a n : ℕ} (ha : 1 < a) (hn : a^1100000000 ≤ n) : a^1095000000 < n :=
  (Nat.pow_lt_pow_right ha (by decide : 1095000000 < 1100000000)).trans_le hn

theorem remainder_zero {n j : ℕ} (hn : 2^1100000000 ≤ n) {a : Index → ℤ}
    (hb : ∀ i ∈ range HighContact.width, (last a i).natAbs ≤ 2^1095000000)
    (hz : eval ![(n:ℤ), (j:ℤ)] (HighContact.remainder a) = 0) :
    ∀ i ∈ range HighContact.width, last a i = 0 := by
  have hlt := remainder_lt (by decide : 1 < 2) hn
  refine power_escape_aux (last a) (fun i hi => (hb i hi).trans_lt hlt) ?_
  simpa only [HighContact.remainder, map_sum, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero] using hz

end LargeContact

theorem large_dvd {n j : ℕ} (hn : 2^1100000000 ≤ n) {A G : Biv}
    (ha : Prime A) (da : A.totalDegree ≤ 20) (ba : ∀ d, (A.coeff d).natAbs ≤ 2^4000)
    (dg : G.totalDegree ≤ 1000) (bg : ∀ d, (G.coeff d).natAbs ≤ 2^54000000)
    (hA : eval ![(n:ℤ), (j:ℤ)] A = 0) (hG : eval ![(n:ℤ), (j:ℤ)] G = 0) : A ∣ G := by
  by_contra hnd
  obtain ⟨a, ⟨i, hi, hne⟩, hb, hr⟩ := LargeContact.relation da ba dg bg
  have hz := congrArg (eval ![(n:ℤ), (j:ℤ)]) hr
  simp only [map_add, map_mul, hA, hG, mul_zero, zero_add, map_zero] at hz
  have h0 := LargeContact.remainder_zero hn hb hz
  have hr0 : HighContact.remainder a = 0 := by
    apply sum_eq_zero
    intro k hk
    rw [h0 k hk, map_zero, zero_mul]
  rw [hr0, add_zero] at hr
  have hd : A ∣ multiplier (Decic.rect HighContact.width (A.degreeOf 1)) (second a) * G := by
    rw [eq_neg_of_add_eq_zero_right hr]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  have hv := HighContact.short_zero (multiplier_support _ _) ((ha.dvd_or_dvd hd).resolve_right hnd)
  rw [hv, zero_mul, add_zero] at hr
  have hu := (mul_eq_zero.mp hr).resolve_right ha.ne_zero
  apply hne
  rcases i with (d|d)|k
  · exact multiplier_zero hu (by simpa [HighContact.basis] using hi : d ∈ Decic.rect HighContact.width 1000)
  · exact multiplier_zero hv (by simpa [HighContact.basis] using hi :
      d ∈ Decic.rect HighContact.width (A.degreeOf 1))
  · exact h0 k (by simpa [HighContact.basis] using hi)

end Erdos699.Peaks.Eight.Quint
