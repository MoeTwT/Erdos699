module

public import Erdos699.EightProjectedCost

/-!
# Two simultaneous interpolation tests

A plan specifies the total order used at each grid point. Split these
orders between two polynomials and bound the score of each separately.
This permits a larger class of integral projections.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025
open TwentyThree TwentyFour TwentyFour.Axis
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

def Plan.first (w : Plan) (extra : Finset GridPt) (p : GridPt) :=
  w.order p / 2 + if p ∈ extra then 1 else 0

def Plan.second (w : Plan) (extra : Finset GridPt) (p : GridPt) :=
  w.order p - w.first extra p

def fee (u : ℕ) (U : Finset ℕ) (m : GridPt → ℕ) :=
  ∑ t ∈ range 8, ∑ s ∈ band u U t, m (t,s) * (m (t,s) + 1) / 2

def Plan.doubleNeed (w : Plan) (u k : ℕ) :=
  (∑ i ∈ range 8, w.r i * base u k i) -
    (34000024 + (∑ i ∈ range 8, w.a i)*1000002 + (∑ i ∈ range 8, w.b i)*1000002)

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem paired_bound {u : ℕ} {U : Finset ℕ} (hu : u ∈ frees)
    (he : strongMarks n j u = U) (w : Plan) (extra : Finset GridPt)
    (h₄ : fee u U (w.first extra) ≤ 169) (h₅ : fee u U (w.second extra) ≤ 169) :
    w.doubleNeed u U.card ≤ w.r 5*(levels n).a + w.r 1*(levels n).b +
      w.r 0*(levels n).c + w.r 2*(levels n).d := by
  subst U
  let S := cloud u (strongMarks n j u)
  have hb := grid_bounds hij hj hbad hu
  have hg (p) (hp : p ∈ S) : p.1 < 8 ∧ p.2 < 8 := by
    obtain ⟨ht,hs⟩ := hb p hp
    omega
  have h₁ := side_cap hij hj hbad hr hb false w.a
  have h₂ := side_cap hij hj hbad hr hb true w.b
  have h₆ := score_full hij hj hbad hr hg (le_refl 17) (w.first extra) (by
    unfold S
    rw [cloud_sum]
    exact h₄)
  have h₇ := score_full hij hj hbad hr hg (le_refl 17) (w.second extra) (by
    unfold S
    rw [cloud_sum]
    exact h₅)
  have h₃ : (∑ p ∈ S, w.order p * score n j p) ≤ 34000024 := by
    refine le_trans ?_ (Nat.add_le_add h₆ h₇)
    rw [← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by unfold Plan.second;omega)
  have hh : (∑ p ∈ S, w.r p.1 * score n j p) ≤
      34000024 + (∑ i ∈ range 8, w.a i)*1000002 + (∑ i ∈ range 8, w.b i)*1000002 := by
    refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add h₃ h₁) h₂)
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [← Nat.add_mul,← Nat.add_mul]
    apply Nat.mul_le_mul_right
    simp only [Plan.order,proj,Bool.false_eq_true,ite_false,ite_true]
    omega
  have hm := sum_le_sum (s:=range 8) fun i hi =>
    Nat.mul_le_mul_left (w.r i) (band_mass hij hj hbad hr hu (mem_range.mp hi))
  simp only [Nat.mul_add,sum_add_distrib,mul_sum] at hm
  unfold S at hh
  rw [cloud_sum] at hh
  have hl : (∑ i ∈ range 8, w.r i * loss (levels n) i) =
      w.r 5*(levels n).a + w.r 1*(levels n).b +
      w.r 0*(levels n).c + w.r 2*(levels n).d := by
    simp only [sum_range_succ,sum_range_zero,zero_add,loss,mul_zero,add_zero]
    omega
  rw [← hl]
  unfold Plan.doubleNeed
  exact Nat.sub_le_iff_le_add.mpr (hm.trans (Nat.add_le_add_left hh _))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
