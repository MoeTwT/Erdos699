module

public import Erdos699.EightLongEscape
import all Erdos699.EightQuintElimPower
import all Erdos699.EightQuintEscape

/-!
# A larger coefficient bound in degrees at most twelve

The elimination rectangle has at most twelve layers of multiples of G.
The saved space raises the allowable height to 40700000 bits.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.TightContact
open Finset MvPolynomial LongContact
open Decic (rect rect_card mem_rect weighted_dependence)

set_option Elab.async false
set_option maxRecDepth 4000
set_option exponentiation.threshold 40700000
set_option maxHeartbeats 1800000

def height : Index → ℕ
  | .inl (.inl _) => 4000
  | .inl (.inr _) => 40700000
  | .inr _ => 0

theorem bits {k : ℕ} (hk : k ≤ 12) :
    (495000000 + 40) * (rect (LongContact.width + 1000) (1000+k)).card < ∑ i ∈ LongContact.basis k, (495000000 - height i) := by
  simp only [LongContact.basis, sum_disjSum, height, sum_const, nsmul_eq_mul, Nat.cast_id, rect_card, card_range, LongContact.width_eq]
  omega

theorem height_le (i : Index) : height i ≤ 495000000 := by
  rcases i with (e|e)|i <;> simp [height]

theorem column_height {A G : Biv} (ba : ∀ d, (A.coeff d).natAbs ≤ 2^4000)
    (bg : ∀ d, (G.coeff d).natAbs ≤ 2^40700000) (i : Index) (d : Exp2) :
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

theorem relation {A G : Biv} (da : A.totalDegree ≤ 12)
    (ba : ∀ d, (A.coeff d).natAbs ≤ 2^4000) (dg : G.totalDegree ≤ 1000)
    (bg : ∀ d, (G.coeff d).natAbs ≤ 2^40700000) :
    ∃ a : Index → ℤ, (∃ i ∈ LongContact.basis (A.degreeOf 1), a i ≠ 0) ∧
      (∀ i ∈ range LongContact.width, (last a i).natAbs ≤ 2^495000000) ∧
      multiplier (rect LongContact.width 1000) (first a) * A +
      multiplier (rect LongContact.width (A.degreeOf 1)) (second a) * G + LongContact.remainder a = 0 := by
  have hk := (degreeOf_le_totalDegree A 1).trans da
  obtain ⟨a, ha, hb, hc⟩ := weighted_dependence (LongContact.basis (A.degreeOf 1))
    (rect (LongContact.width + 1000) (1000 + A.degreeOf 1)) (r := 495000000) (b := 40) height
    (LongContact.count (hk.trans (by decide))) (fun i _ => height_le i) (bits hk)
    (fun i e => (column A G i).coeff e) (fun i _ e _ => column_height ba bg i e)
  refine ⟨a, ha, fun i hi => hb (.inr i) (by simpa [LongContact.basis] using hi), ?_⟩
  rw [← LongContact.blocks]
  ext e
  rw [coeff_sum]
  simp only [coeff_C_mul]
  by_cases he : e ∈ rect (LongContact.width + 1000) (1000 + A.degreeOf 1)
  · exact hc e he
  apply sum_eq_zero
  intro i hi
  have hh : e ∉ (column A G i).support := fun h => he (LongContact.column_rect (da.trans (by decide)) dg i hi h)
  rw [notMem_support_iff.mp hh, mul_zero]

theorem tight_dvd {n j : ℕ} (hn : 2^500000000 ≤ n) {A G : Biv}
    (ha : Prime A) (da : A.totalDegree ≤ 12) (ba : ∀ d, (A.coeff d).natAbs ≤ 2^4000)
    (dg : G.totalDegree ≤ 1000) (bg : ∀ d, (G.coeff d).natAbs ≤ 2^40700000)
    (hA : eval ![(n:ℤ), (j:ℤ)] A = 0) (hG : eval ![(n:ℤ), (j:ℤ)] G = 0) : A ∣ G := by
  by_contra hnd
  obtain ⟨a, ⟨i, hi, hne⟩, hb, hr⟩ := relation da ba dg bg
  have hz := congrArg (eval ![(n:ℤ), (j:ℤ)]) hr
  simp only [map_add, map_mul, hA, hG, mul_zero, zero_add, map_zero] at hz
  have h0 := LongContact.remainder_zero hn hb hz
  have hr0 : LongContact.remainder a = 0 := by
    apply sum_eq_zero
    intro k hk
    rw [h0 k hk, map_zero, zero_mul]
  rw [hr0, add_zero] at hr
  have hd : A ∣ multiplier (Decic.rect LongContact.width (A.degreeOf 1)) (second a) * G := by
    rw [eq_neg_of_add_eq_zero_right hr]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  have hv := LongContact.short_zero (multiplier_support _ _) ((ha.dvd_or_dvd hd).resolve_right hnd)
  rw [hv, zero_mul, add_zero] at hr
  have hu := (mul_eq_zero.mp hr).resolve_right ha.ne_zero
  apply hne
  rcases i with (d|d)|k
  · exact multiplier_zero hu (by simpa [LongContact.basis] using hi : d ∈ Decic.rect LongContact.width 1000)
  · exact multiplier_zero hv (by simpa [LongContact.basis] using hi :
      d ∈ Decic.rect LongContact.width (A.degreeOf 1))
  · exact h0 k (by simpa [LongContact.basis] using hi)

end Erdos699.Peaks.Eight.Quint.TightContact
