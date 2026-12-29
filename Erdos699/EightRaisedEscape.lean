module

public import Erdos699.EightHighEscape
import all Erdos699.EightHighRect
import all Erdos699.EightQuintEscape

/-! # Elimination for an equation of degree at most thirty-five -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Raised
open Finset MvPolynomial HighContact
open Decic (rect rect_card mem_rect weighted_dependence)

set_option Elab.async false
set_option maxRecDepth 5000
set_option exponentiation.threshold 1000000
set_option maxHeartbeats 2000000

def height : Index → ℕ
  | .inl (.inl _) => 5000
  | .inl (.inr _) => 1000000
  | .inr _ => 0

theorem count {k : ℕ} (hk : k ≤ 35) : (HighContact.basis k).card < 2^40 := by
  rw [HighContact.basis, card_disjSum, card_disjSum, rect_card, rect_card, card_range, width_eq]
  omega

theorem bits {k : ℕ} (hk : k ≤ 35) :
    (495000000 + 40) * (rect (width + 1000) (1000+k)).card < ∑ i ∈ HighContact.basis k, (495000000 - height i) := by
  simp only [HighContact.basis, sum_disjSum, height, sum_const, nsmul_eq_mul, Nat.cast_id, rect_card, card_range, width_eq]
  omega

theorem height_le (i : Index) : height i ≤ 495000000 := by
  rcases i with (e|e)|i <;> simp [height]

theorem column_height {A G : Biv} (ba : ∀ d, (A.coeff d).natAbs ≤ 2^5000)
    (bg : ∀ d, (G.coeff d).natAbs ≤ 2^1000000) (i : Index) (d : Exp2) :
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

theorem column_rect {A G : Biv} (da : A.totalDegree ≤ 35) (dg : G.totalDegree ≤ 1000)
    (i : Index) (hi : i ∈ HighContact.basis (A.degreeOf 1)) :
    (column A G i).support ⊆ rect (width + 1000) (1000 + A.degreeOf 1) := by
  rcases i with (e|e)|i
  · exact mul_rect ((degreeOf_le_totalDegree A 0).trans (da.trans (by decide))) le_rfl
      (by simpa [HighContact.basis] using hi)
  · rw [Nat.add_comm 1000]
    exact mul_rect ((degreeOf_le_totalDegree G 0).trans dg)
      ((degreeOf_le_totalDegree G 1).trans dg) (by simpa [HighContact.basis] using hi)
  · have hi' : i < width := by simpa [HighContact.basis] using hi
    intro d hd
    rw [column, X_pow_eq_monomial, mem_support_iff, coeff_monomial] at hd
    have he : d = Finsupp.single (0 : Fin 2) i := by
      by_contra hn
      exact hd (ite_eq_right hn)
    subst d
    rw [mem_rect, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    omega

theorem relation {A G : Biv} (da : A.totalDegree ≤ 35)
    (ba : ∀ d, (A.coeff d).natAbs ≤ 2^5000) (dg : G.totalDegree ≤ 1000)
    (bg : ∀ d, (G.coeff d).natAbs ≤ 2^1000000) :
    ∃ a : Index → ℤ, (∃ i ∈ HighContact.basis (A.degreeOf 1), a i ≠ 0) ∧
      (∀ i ∈ range width, (last a i).natAbs ≤ 2^495000000) ∧
      multiplier (rect width 1000) (first a) * A +
      multiplier (rect width (A.degreeOf 1)) (second a) * G + HighContact.remainder a = 0 := by
  have hk := (degreeOf_le_totalDegree A 1).trans da
  obtain ⟨a, ha, hb, hc⟩ := weighted_dependence (HighContact.basis (A.degreeOf 1))
    (rect (width + 1000) (1000 + A.degreeOf 1)) (r := 495000000) (b := 40) height
    (count hk) (fun i _ => height_le i) (bits hk)
    (fun i e => (column A G i).coeff e) (fun i _ e _ => column_height ba bg i e)
  refine ⟨a, ha, fun i hi => hb (.inr i) (by simpa [HighContact.basis] using hi), ?_⟩
  rw [← HighContact.blocks]
  ext e
  rw [coeff_sum]
  simp only [coeff_C_mul]
  by_cases he : e ∈ rect (width + 1000) (1000 + A.degreeOf 1)
  · exact hc e he
  apply sum_eq_zero
  intro i hi
  have hh : e ∉ (column A G i).support := fun h => he (column_rect da dg i hi h)
  rw [notMem_support_iff.mp hh, mul_zero]

theorem common_dvd {n j : ℕ} (hn : 2^500000000 ≤ n) {A G : Biv}
    (ha : Prime A) (da : A.totalDegree ≤ 35) (ba : ∀ d, (A.coeff d).natAbs ≤ 2^5000)
    (dg : G.totalDegree ≤ 1000) (bg : ∀ d, (G.coeff d).natAbs ≤ 2^1000000)
    (hA : eval ![(n:ℤ), (j:ℤ)] A = 0) (hG : eval ![(n:ℤ), (j:ℤ)] G = 0) : A ∣ G := by
  by_contra hnd
  obtain ⟨a, ⟨i, hi, hne⟩, hb, hr⟩ := Raised.relation da ba dg bg
  have hz := congrArg (eval ![(n:ℤ), (j:ℤ)]) hr
  simp only [map_add, map_mul, hA, hG, mul_zero, zero_add, map_zero] at hz
  have h0 := HighContact.remainder_zero hn hb hz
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

end Erdos699.Peaks.Eight.Quint.Raised
