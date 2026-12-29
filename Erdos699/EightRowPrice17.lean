module

public import Erdos699.EightHighEighteen
public import Erdos699.EightPairCap29
public import Erdos699.EightGeoSignedAxisBound
import all Erdos699.EightSixteenFree
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Row weights and the degree-seventeen bound on the full grid -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive
open MvPolynomial Finset Solo ShortSpan Centered TwentyFour TwentyThree
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

theorem score17 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    {k : ℕ} (hk : k ≤ 17) (m : GridPt → ℕ)
    (ht : (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ budget k) :
    (∑ p ∈ points n j, m p * TwentyThree.score n j p) ≤ 1000000*k+12 := by
  by_contra! h
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  suffices hr' : ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^3825) ∧
      eval ![(n:ℤ),(j:ℤ)] F = 0 by
    obtain ⟨F,hf,hd,hb,hz⟩ := hr'
    exact Geo.High.degree_seventeen hij hj hbad hr hf (hd.trans hk)
      (fun e => (hb e).trans (Nat.pow_le_pow_right (by decide) (by decide : 3825 ≤ 3840))) hz
  apply exact_root (PeakBoundary.triple_large hij hj hbad hp) hij.le (by omega)
    (hk.trans (by decide)) (point_bounds hij hj hbad) ht
  refine (Nat.pow_lt_pow_right (by omega : 1 < n) h).trans_le ?_
  rw [← prod_pow_eq_pow_sum,← prod_pow]
  refine prod_le_prod fun p hp => ?_
  have hpos : 0 < Nat.gcd (n-p.1) (j-p.2) :=
    Nat.gcd_pos_of_pos_left _ (by have := (mem_points.mp hp).1; omega)
  rw [← pow_mul, Nat.mul_comm (m p) 1000000, pow_mul _ 1000000, Nat.mul_comm (m p), pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self n (pow_pos hpos _).ne') _

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem cap17 {k c z : ℕ} (hk : k ≤ 17)
    (hp : Pick (score n j) (points n j) c z)
    (ht : c ≤ budget k) : z ≤ 1000000*k+12 := by
  obtain ⟨m,hm,hw⟩ := hp
  exact hw.trans (score17 hij hj hbad hr hk m (hm.trans ht))

omit hij hj hbad hr in
theorem count_rows : strongCount n j =
      (rowPoints n j 0).card +
       (rowPoints n j 1).card +
       (rowPoints n j 2).card +
       (rowPoints n j 3).card +
       (rowPoints n j 4).card +
       (rowPoints n j 5).card +
       (rowPoints n j 6).card +
       (rowPoints n j 7).card := by
  have h := Axis.split_rows n j (fun _ => 1)
  simp only [Axis.pay,massOf,sum_const,smul_eq_mul,mul_one,points_card] at h
  exact h

omit hij hj hbad hr in
theorem pick_rows (m : ℕ → ℕ) :
    Pick (score n j) (points n j)
      ((rowPoints n j 0).card * (m 0 * (m 0 + 1) / 2) +
       (rowPoints n j 1).card * (m 1 * (m 1 + 1) / 2) +
       (rowPoints n j 2).card * (m 2 * (m 2 + 1) / 2) +
       (rowPoints n j 3).card * (m 3 * (m 3 + 1) / 2) +
       (rowPoints n j 4).card * (m 4 * (m 4 + 1) / 2) +
       (rowPoints n j 5).card * (m 5 * (m 5 + 1) / 2) +
       (rowPoints n j 6).card * (m 6 * (m 6 + 1) / 2) +
       (rowPoints n j 7).card * (m 7 * (m 7 + 1) / 2))
      (m 0 * axisRow n j 0 +
       m 1 * axisRow n j 1 +
       m 2 * axisRow n j 2 +
       m 3 * axisRow n j 3 +
       m 4 * axisRow n j 4 +
       m 5 * axisRow n j 5 +
       m 6 * axisRow n j 6 +
       m 7 * axisRow n j 7) := by
  refine ⟨fun p => m p.1,?_,?_⟩
  · have h := Axis.split_rows n j (fun p => m p.1 * (m p.1 + 1) / 2)
    simp only [Axis.pay,massOf,rowPoints_sum,sum_const,smul_eq_mul,← rowPoints_card] at h
    exact h.le
  · have h := Axis.split_rows n j (fun p => m p.1 * score n j p)
    simp only [Axis.pay,massOf,rowPoints_sum,← Finset.mul_sum] at h
    simp only [axisRow,massOf,rowPoints_sum]
    exact h.ge

end Erdos699.Peaks.Eight.Quint.TwentyFive
