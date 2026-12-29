module

public import Erdos699.EightDoubleRect
import all Erdos699.EightQuintElimPower
import all Erdos699.EightQuintEscape

/-!
# Elimination against a prime factor of degree at most ten

A bounded integral relation between multiples of A and G and pure powers
of X has zero remainder at a sufficiently large common zero. If A does
not divide G, primality makes A divide the second multiplier. Its short
Y support forces that multiplier to vanish, a contradiction.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial

set_option Elab.async false
set_option maxRecDepth 4000
set_option exponentiation.threshold 8000000
set_option maxHeartbeats 1800000

namespace Decic

def remainder (a : Index → ℤ) : Biv := ∑ i ∈ range width, C (last a i) * X 0 ^ i

theorem blocks (A G : Biv) (k : ℕ) (a : Index → ℤ) :
    ∑ i ∈ basis k, C (a i) * column A G i =
    multiplier (rect width 59) (first a) * A + multiplier (rect width k) (second a) * G +
    remainder a := by
  simp only [basis, sum_disjSum, column, multiplier, first, second, remainder, last,
    sum_mul, ← mul_assoc, C_mul_monomial, mul_one]

theorem relation {A G : Biv} (da : A.totalDegree ≤ 10)
    (ba : ∀ d, (A.coeff d).natAbs ≤ 2^4000) (dg : G.totalDegree ≤ 59)
    (bg : ∀ d, (G.coeff d).natAbs ≤ 2^8000000) :
    ∃ a : Index → ℤ, (∃ i ∈ basis (A.degreeOf 1), a i ≠ 0) ∧
      (∀ i ∈ range width, (last a i).natAbs ≤ 2^95000000) ∧
      multiplier (rect width 59) (first a) * A +
      multiplier (rect width (A.degreeOf 1)) (second a) * G + remainder a = 0 := by
  have hk := (degreeOf_le_totalDegree A 1).trans da
  obtain ⟨a, ha, hb, hc⟩ := weighted_dependence (basis (A.degreeOf 1))
    (rect (width + 59) (59 + A.degreeOf 1)) (r := 95000000) (b := 23) height
    (count hk) (fun i _ => height_le i) (bits hk)
    (fun i e => (column A G i).coeff e) (fun i _ e _ => column_height ba bg i e)
  refine ⟨a, ha, fun i hi => hb (.inr i) (by simpa [basis] using hi), ?_⟩
  rw [← blocks]
  ext e
  rw [coeff_sum]
  simp only [coeff_C_mul]
  by_cases he : e ∈ rect (width + 59) (59 + A.degreeOf 1)
  · exact hc e he
  apply sum_eq_zero
  intro i hi
  have hh : e ∉ (column A G i).support := fun h => he (column_rect da dg i hi h)
  rw [notMem_support_iff.mp hh, mul_zero]

theorem short_zero {A V : Biv} (hV : V.support ⊆ rect width (A.degreeOf 1))
    (hd : A ∣ V) : V = 0 := by
  by_contra hn
  obtain ⟨d, hd'⟩ := support_nonempty.mpr hn
  have hp := (mem_rect.mp (hV hd')).2
  have hlt : V.degreeOf 1 < A.degreeOf 1 :=
    (degreeOf_lt_iff (Nat.zero_lt_of_lt hp)).mpr fun _ he => (mem_rect.mp (hV he)).2
  obtain ⟨U, rfl⟩ := hd
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hlt
  omega

set_option exponentiation.threshold 100000000 in
private theorem remainder_lt {a n : ℕ} (ha : 1 < a) (hn : a^100000000 ≤ n) : a^95000000 < n :=
  (Nat.pow_lt_pow_right ha (by decide : 95000000 < 100000000)).trans_le hn

theorem remainder_zero {n j : ℕ} (hn : 2^100000000 ≤ n) {a : Index → ℤ}
    (hb : ∀ i ∈ range width, (last a i).natAbs ≤ 2^95000000)
    (hz : eval ![(n:ℤ), (j:ℤ)] (remainder a) = 0) :
    ∀ i ∈ range width, last a i = 0 := by
  have hlt := remainder_lt (by decide : 1 < 2) hn
  refine power_escape_aux (last a) (fun i hi => (hb i hi).trans_lt hlt) ?_
  simpa only [remainder, map_sum, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero] using hz

end Decic

/-- The auxiliary polynomial may have degree as high as 59 and eight
million bits per coefficient. -/
theorem wide_decic_dvd {n j : ℕ} (hn : 2^100000000 ≤ n) {A G : Biv}
    (ha : Prime A) (da : A.totalDegree ≤ 10) (ba : ∀ d, (A.coeff d).natAbs ≤ 2^4000)
    (dg : G.totalDegree ≤ 59) (bg : ∀ d, (G.coeff d).natAbs ≤ 2^8000000)
    (hA : eval ![(n:ℤ), (j:ℤ)] A = 0) (hG : eval ![(n:ℤ), (j:ℤ)] G = 0) : A ∣ G := by
  by_contra hnd
  obtain ⟨a, ⟨i, hi, hne⟩, hb, hr⟩ := Decic.relation da ba dg bg
  have hz := congrArg (eval ![(n:ℤ), (j:ℤ)]) hr
  simp only [map_add, map_mul, hA, hG, mul_zero, zero_add, map_zero] at hz
  have h0 := Decic.remainder_zero hn hb hz
  have hr0 : Decic.remainder a = 0 := by
    apply sum_eq_zero
    intro k hk
    rw [h0 k hk, map_zero, zero_mul]
  rw [hr0, add_zero] at hr
  have hd : A ∣ multiplier (Decic.rect Decic.width (A.degreeOf 1)) (second a) * G := by
    rw [eq_neg_of_add_eq_zero_right hr]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  have hv := Decic.short_zero (multiplier_support _ _) ((ha.dvd_or_dvd hd).resolve_right hnd)
  rw [hv, zero_mul, add_zero] at hr
  have hu := (mul_eq_zero.mp hr).resolve_right ha.ne_zero
  apply hne
  rcases i with (d|d)|k
  · exact multiplier_zero hu (by simpa [Decic.basis] using hi : d ∈ Decic.rect Decic.width 59)
  · exact multiplier_zero hv (by simpa [Decic.basis] using hi :
      d ∈ Decic.rect Decic.width (A.degreeOf 1))
  · exact h0 k (by simpa [Decic.basis] using hi)

/-- In particular two small decics with a large common zero are divisible
by the same prime factor through that point. -/
theorem decic_dvd {n j : ℕ} (hn : 2^100000000 ≤ n) {A G : Biv}
    (ha : Prime A) (_hlo : 1 ≤ A.totalDegree) (da : A.totalDegree ≤ 10)
    (ba : ∀ d, (A.coeff d).natAbs ≤ 2^4000)
    (dg : G.totalDegree ≤ 10) (bg : ∀ d, (G.coeff d).natAbs ≤ 2^4000)
    (hA : eval ![(n:ℤ), (j:ℤ)] A = 0) (hG : eval ![(n:ℤ), (j:ℤ)] G = 0) : A ∣ G := by
  exact wide_decic_dvd hn ha da ba (dg.trans (by decide))
    (fun d => (bg d).trans (Nat.pow_le_pow_right (by decide) (by decide))) hA hG

end Erdos699.Peaks.Eight.Quint
