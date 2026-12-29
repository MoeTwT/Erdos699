module

public import Erdos699.EightCentralFactor
public import Erdos699.EightProjectedCenter
import all Erdos699.EightPeakTight5102

/-! # A prime equation from three strong marks on row 7 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.PeakBoundary
open Nine Nine.Combine ProductTree Hk.Neighbors
set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 10000000
set_option maxRecDepth 50000

namespace SevenPeak

private def tree0 : Branch :=
  (.cut 684 ⟨0,748770,627337,0⟩
    (.tip 1 [])
    (.cut 48 ⟨0,0,608171,734654⟩
      (.tip 1 [])
      (.tip 1 [])
      (.cut 105 ⟨713600,0,0,807250⟩
        (.cut 121 ⟨0,0,536751,869854⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(7,686),(3,57)])
          (.tip 1 [(7,722),(3,57)]))
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(4,200),(3,697)]))
      (.cut 634 ⟨0,646569,779383,0⟩
        (.tip 1 [])
        (.cut 713 ⟨747613,0,743222,0⟩
          (.cut 693 ⟨0,0,842787,603480⟩
            (.tip 1 [])
            (.tip 1 [])
            (.cut 28 ⟨0,0,792455,674001⟩
              (.tip 1 [])
              (.tip 1 [])
              (.cut 694 ⟨0,0,768272,689743⟩
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(4,694),(3,58)])
                (.tip 1 [(7,690),(3,634),(3,38)]))
              (.cut 625 ⟨0,0,814735,646789⟩
                (.tip 1 [])
                (.tip 1 [])
                (.cut 40 ⟨707987,0,805591,0⟩
                  (.tip 1 [(7,50),(6,43)])
                  (.tip 1 [])
                  (.tip 1 [(7,50),(3,43),(3,39)])
                  (.tip 1 []))
                (.cut 34 ⟨698608,0,821438,0⟩
                  (.tip 1 [(7,682),(6,638)])
                  (.tip 1 [])
                  (.tip 1 [(10,43),(3,39)])
                  (.tip 1 []))))
            (.cut 18 ⟨0,577237,877889,0⟩
              (.tip 1 [])
              (.cut 4 ⟨545736,0,943750,0⟩
                (.cut 24 ⟨0,0,956067,541873⟩
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(3,706),(10,687)])
                  (.cut 728 ⟨0,523992,944858,0⟩
                    (.tip 1 [])
                    (.tip 1 [(10,729)])
                    (.tip 1 [(10,687)])
                    (.tip 1 [])))
                (.tip 1 [])
                (.cut 3 ⟨625141,0,894023,0⟩
                  (.cut 20 ⟨0,554866,913469,0⟩
                    (.tip 1 [])
                    (.tip 1 [(7,706),(6,728)])
                    (.tip 1 [(7,703),(6,31)])
                    (.tip 1 []))
                  (.tip 1 [])
                  (.tip 1 [(7,703),(3,31),(3,39)])
                  (.tip 1 []))
                (.tip 1 []))
              (.cut 699 ⟨0,598881,852239,0⟩
                (.tip 1 [])
                (.tip 1 [(10,692),(3,39)])
                (.cut 671 ⟨0,618097,833816,0⟩
                  (.tip 1 [])
                  (.tip 1 [(10,671),(3,39)])
                  (.tip 1 [(10,617),(3,39)])
                  (.tip 1 []))
                (.tip 1 []))
              (.tip 1 [])))
          (.tip 1 [])
          (.cut 509 ⟨812002,0,699899,0⟩
            (.tip 1 [(4,700),(3,58)])
            (.tip 1 [])
            (.tip 1 [(4,109),(3,697)])
            (.tip 1 []))
          (.tip 1 []))
        (.cut 510 ⟨813000,0,699409,0⟩
          (.cut 74 ⟨0,701452,721496,0⟩
            (.tip 1 [])
            (.cut 636 ⟨0,0,736338,703497⟩
              (.tip 1 [])
              (.tip 1 [])
              (.cut 58 ⟨728481,0,0,698432⟩
                (.tip 1 [(4,700),(9,683),(3,58)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(10,683),(3,58)]))
              (.cut 724 ⟨0,674806,755300,0⟩
                (.tip 1 [])
                (.cut 26 ⟨729884,0,756326,0⟩
                  (.tip 1 [(4,694),(9,695),(3,58)])
                  (.tip 1 [])
                  (.tip 1 [(3,700),(10,60),(3,58)])
                  (.tip 1 []))
                (.cut 58 ⟨750184,0,0,676728⟩
                  (.tip 1 [(3,700),(10,691),(3,58)])
                  (.tip 1 [])
                  (.tip 1 [])
                  (.tip 1 [(10,691),(3,36)]))
                (.tip 1 [])))
            (.cut 696 ⟨674406,710423,0,0⟩
              (.cut 708 ⟨0,715344,703513,0⟩
                (.tip 1 [])
                (.tip 1 [(6,109),(7,683),(3,696)])
                (.tip 1 [(3,109),(10,114)])
                (.tip 1 []))
              (.cut 58 ⟨728481,0,0,698432⟩
                (.tip 1 [(3,109),(10,683),(3,58)])
                (.tip 1 [])
                (.tip 1 [])
                (.tip 1 [(10,683),(3,58)]))
              (.tip 1 [])
              (.tip 1 []))
            (.tip 1 []))
          (.tip 1 [])
          (.cut 459 ⟨804000,687531,0,0⟩
            (.cut 696 ⟨674406,710423,0,0⟩
              (.tip 1 [(3,109),(10,114)])
              (.tip 1 [(4,109),(3,58)])
              (.tip 1 [])
              (.tip 1 []))
            (.cut 383 ⟨832000,0,0,663929⟩
              (.tip 1 [(4,109),(3,58)])
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(3,697)]))
            (.tip 1 [])
            (.tip 1 []))
          (.tip 1 []))
        (.tip 1 [])))
    (.cut 719 ⟨672708,711560,0,0⟩
      (.cut 138 ⟨0,876522,477910,0⟩
        (.tip 1 [])
        (.cut 717 ⟨0,0,461631,887236⟩
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(4,686),(3,726)])
          (.cut 190 ⟨0,812546,566839,0⟩
            (.tip 1 [])
            (.cut 711 ⟨0,0,584461,810885⟩
              (.tip 1 [])
              (.tip 1 [])
              (.tip 1 [(4,698),(7,112),(3,675)])
              (.tip 1 [(3,680),(10,716)]))
            (.cut 137 ⟨0,835426,535863,0⟩
              (.tip 1 [])
              (.tip 1 [(4,698),(7,224),(3,675)])
              (.tip 1 [(4,701),(7,119),(3,235)])
              (.tip 1 []))
            (.tip 1 [])))
        (.cut 156 ⟨0,887305,0,835149⟩
          (.tip 1 [])
          (.tip 1 [(4,686),(7,138),(3,726)])
          (.tip 1 [])
          (.tip 1 [(7,140),(3,707)]))
        (.tip 1 []))
      (.cut 195 ⟨0,0,539804,861252⟩
        (.tip 1 [])
        (.tip 1 [])
        (.tip 1 [(4,686),(3,697)])
        (.cut 58 ⟨724903,0,0,702011⟩
          (.tip 1 [(7,722),(3,57)])
          (.tip 1 [])
          (.tip 1 [])
          (.tip 1 [(3,697)])))
      (.tip 1 [])
      (.tip 1 []))
    (.tip 1 []))

private theorem checked0 :
    ProductTree.inspect fullTable ⟨3,10,13,7⟩ 23899166 ⟨999999,999999,999999,999999⟩ tree0 = true := by
  decide +kernel

end SevenPeak
open SevenPeak in
theorem seven_root_peak {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    Quad.dot ⟨3,10,13,7⟩ (levels n) < 23899166 := by
  choose pos ht hd using fun p => Slots.locate (by decide : 1 ≤ 8) n p
  have he : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad he (hd 2) (hd 3) (hd 5) (hd 7)
  have hv := full_valid hin (triple_large hij hj hbad (Or.inr (Or.inl hr)))
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hin.hn14)
  exact ProductTree.sound hv hm checked0

end Erdos699.Peaks.Eight.PeakBoundary

namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
open Finset MvPolynomial Slots Nine Solo ShortSpan TwentyThree TwentyFour.Axis
set_option Elab.async false
set_option maxHeartbeats 2500000

def Plan.need29 (w : Plan) (u k : ℕ) :=
  (∑ i ∈ range 8, w.r i * base u k i) -
    (29000136 + (∑ i ∈ range 8, w.a i)*1000002 + (∑ i ∈ range 8, w.b i)*1000002)

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem root_of_plan {u : ℕ} {U : Finset ℕ} (hu : u ∈ frees)
    (he : strongMarks n j u = U) (w : Plan) (hc : w.cost u U ≤ 460)
    (hmx : w.r 5*(levels n).a + w.r 1*(levels n).b +
      w.r 0*(levels n).c + w.r 2*(levels n).d < w.need29 u U.card) :
    ∃ A : Biv, Prime A ∧ 10 ≤ A.totalDegree ∧ A.totalDegree ≤ 27 ∧
      (∀ e, (A.coeff e).natAbs ≤ 2^4000) ∧ eval ![(n:ℤ),(j:ℤ)] A = 0 := by
  subst U
  let S := cloud u (strongMarks n j u)
  have hb := grid_bounds hij hj hbad hu
  have hg (p) (hp : p ∈ S) : p.1 < 8 ∧ p.2 < 8 := by
    obtain ⟨ht,hs⟩ := hb p hp
    omega
  refine Raised.twentyseven_of_score hij hj hbad hr (m:=w.order) hg ?_ ?_
  · unfold S
    rw [cloud_sum]
    exact hc
  by_contra! h₃
  apply hmx.not_ge
  have h₁ := side_cap hij hj hbad hr hb false w.a
  have h₂ := side_cap hij hj hbad hr hb true w.b
  have hh : (∑ p ∈ S, w.r p.1 * score n j p) ≤
      29000136 + (∑ i ∈ range 8, w.a i)*1000002 + (∑ i ∈ range 8, w.b i)*1000002 := by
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
  unfold Plan.need29
  exact Nat.sub_le_iff_le_add.mpr (hm.trans (Nat.add_le_add_left hh _))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected

namespace Erdos699.Peaks.Eight.Quint.Geo.High
open MvPolynomial Finset Solo ShortSpan TwentyFive
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

theorem central_seven_root {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (he : (rowPoints n j 7).card = 3) :
    ∃ A : Biv, Prime A ∧ 10 ≤ A.totalDegree ∧ A.totalDegree ≤ 27 ∧
      (∀ e, (A.coeff e).natAbs ≤ 2^4000) ∧ eval ![(n:ℤ),(j:ℤ)] A = 0 := by
  have hu : 7 ∈ TwentyThree.frees := by decide
  have hp := PeakBoundary.seven_root_peak hij hj hbad hr
  rcases seven_triple hij hj hbad hr he with h|h
  · exact Projected.root_of_plan hij hj hbad hr hu h
      ⟨[13,10,7,10,8,3,6,10],[4,3,2,1],[3,1,0,0]⟩ (by decide +kernel) hp
  · exact Projected.root_of_plan hij hj hbad hr hu h
      ⟨[13,10,7,10,8,3,6,10],[3,1,0,0],[4,3,2,1]⟩ (by decide +kernel) hp

end Erdos699.Peaks.Eight.Quint.Geo.High
