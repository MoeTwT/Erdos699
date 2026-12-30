module

public import Erdos699.EightNeighborReal
public import Erdos699.EightNeighborShiftedScale
import all Erdos699.EightNeighborHighScale
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified three-line estimate for poles 49 and 50

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors.Real57Reserve
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![115423/5120000, 493859/5120000, 101/1024]
def r : Fin 3 → ℝ := ![115423/5120000, 3859/5120000, 1/1024]
def s : Fin 3 → ℝ := ![374577/5120000, 6141/5120000, 1/1024]
def ρ : Fin 3 → ℝ := ![36857490393/14260480000, 1054038869/498658560000, 4340277357/1937592320000]
def A : Fin 3 → ℕ := ![1497, 2299, 2215]
def W : Fin 4 → ℕ := ![2345, 2979, 4676, 0]
def f : Fin 3 → ℝ := ![2127/4000, 1873/4000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,288,28685,12082,5641199,239⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) (scaledPole f57) W (A i) 288 := by
  fin_cases i
  · refine ⟨1,?_,by decide,?_⟩
    · norm_num [s,q,scaledPole,realPole,f57]
    · norm_num [q,r,scaledPole,realPole,f57,W,A,Fin.sum_univ_four]
  · refine ⟨2,?_,by decide,?_⟩
    · norm_num [s,q,scaledPole,realPole,f57]
    · norm_num [q,r,scaledPole,realPole,f57,W,A,Fin.sum_univ_four]
  · refine ⟨2,?_,by decide,?_⟩
    · norm_num [s,q,scaledPole,realPole,f57]
    · norm_num [q,r,scaledPole,realPole,f57,W,A,Fin.sum_univ_four]

def commonSlope : ℝ := 55698357/10000000
def offset : Fin 3 → ℝ := ![301363/200000000, 274223/500000000, 0]

private theorem line0 : intercept f57 plan f 0 ≤ offset 0 ∧ slopeAt f57 plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 115423 5120000 (-379230610) (-379230605) by decide +kernel)
  have z1 := log_bounds (show logTest 374577 5120000 (-261511236) (-261511230) by decide +kernel)
  have z2 := log_bounds (show logTest 384577 5120000 (-258876572) (-258876566) by decide +kernel)
  have z3 := log_bounds (show logTest 36857490393 14260480000 94956675 94956683 by decide +kernel)
  have z4 := log_bounds (show logTest 19143 1250000 (-417896174) (-417896169) by decide +kernel)
  have z5 := log_bounds (show logTest 355107 1250000 (-125847970) (-125847965) by decide +kernel)
  have z6 := log_bounds (show logTest 83991 312500 (-131389484) (-131389479) by decide +kernel)
  have z7 := log_bounds (show logTest 1497 10000 (-189912201) (-189912197) by decide +kernel)
  have z8 := log_bounds (show logTest 83991 625000 (-200704202) (-200704197) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,scaledPole,realPole,f57,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : intercept f57 plan f 1 ≤ offset 1 ∧ slopeAt f57 plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 493859 5120000 (-233865969) (-233865964) by decide +kernel)
  have z1 := log_bounds (show logTest 3859 5120000 (-719050166) (-719050161) by decide +kernel)
  have z2 := log_bounds (show logTest 6141 5120000 (-672592215) (-672592210) by decide +kernel)
  have z3 := log_bounds (show logTest 1054038869 498658560000 (-615929233) (-615929224) by decide +kernel)
  have z4 := log_bounds (show logTest 16857 1250000 (-430613285) (-430613280) by decide +kernel)
  have z5 := log_bounds (show logTest 557893 1250000 (-80673167) (-80673161) by decide +kernel)
  have z6 := log_bounds (show logTest 135259 312500 (-83741303) (-83741298) by decide +kernel)
  have z7 := log_bounds (show logTest 2299 10000 (-147011087) (-147011083) by decide +kernel)
  have z8 := log_bounds (show logTest 135259 625000 (-153056022) (-153056016) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,scaledPole,realPole,f57,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : intercept f57 plan f 2 ≤ offset 2 ∧ slopeAt f57 plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 101 1024 (-231635131) (-231635127) by decide +kernel)
  have z1 := log_bounds (show logTest 3 1024 (-583285953) (-583285950) by decide +kernel)
  have z2 := log_bounds (show logTest 1 1024 (-693147182) (-693147179) by decide +kernel)
  have z3 := log_bounds (show logTest 4340277357 1937592320000 (-610126320) (-610126311) by decide +kernel)
  have z4 := log_bounds (show logTest 443 1000 (-81418553) (-81418549) by decide +kernel)
  have z5 := log_bounds (show logTest 443 2000 (-150733271) (-150733267) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,scaledPole,realPole,f57,W,f,plan,Fin.sum_univ_four] at *
  linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5]

private theorem lines (i : Fin 3) : intercept f57 plan f i ≤ offset i ∧ slopeAt f57 plan f i ≤ commonSlope := by
  fin_cases i
  · exact line0
  · exact line1
  · exact line2

private theorem shape (i : Fin 3) :
    0 < r i ∧ 0 < ρ i ∧ plan.μ < plan.α i ∧
      r i ^ 2 * plan.μ * (2 * plan.α i - plan.μ) ≤ ρ i ^ 2 * 4 * (plan.α i - plan.μ) ^ 2 ∧
      plan.μ * f i ∈ Set.Icc 0 plan.μ := by
  fin_cases i <;> norm_num [r,ρ,LinePlan.α,LinePlan.μ,A,f,plan,Set.mem_Icc]

theorem valid : Valid f57 plan := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,decay,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,?_,?_,?_,support_of_tangents f57 plan f offset commonSlope shape lines ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [q,plan] at h
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [q,ρ,plan]
  · intro i
    fin_cases i <;> norm_num [ρ,plan]
  · intro i
    fin_cases i <;> norm_num [q,plan,scaledPole,realPole,f57]
  · intro i
    fin_cases i <;> norm_num [r,plan]
  · intro i
    fin_cases i <;> norm_num [s,plan]
  · intro i
    fin_cases i <;> norm_num [q,s,plan]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [q,s,plan]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [r,q,scaledPole,realPole,f57,plan]
  · norm_num [Fin.sum_univ_four,plan,W]
  · norm_num [q,plan,scaledPole,realPole,f57]
  · norm_num [q,plan,scaledPole,realPole,f57]
  · norm_num [Fin.sum_univ_three,offset,commonSlope,LinePlan.μ,plan]

private theorem shifted : ArchBound f57 2345 2979 4676 288 28684 26571 (-417451) := by
  have hv : ShiftedScale.Estimate f57 {plan with start := 26571} 28684 2113 10 :=
    ⟨HighScale.rescale valid (by decide) (by decide) (by decide),
      by decide, by decide, by decide, by decide, by decide⟩
  have hA : Budget {plan with start := 26571, fee := 10} (-417451) := by
    norm_num [Budget, LinePlan.μ, plan]
  exact @ShiftedScale.arch_of_valid _ _ _ _ _ _ hv hA (by decide) (by decide) (by decide)

set_option exponentiation.threshold 2000000000
open Nine HighScale

theorem price {n : ℕ} {w : Quad}
    (hn : 2^1100000000 ≤ n) (hin : JointSlots.Input n w) :
    4991770000000 ≤ price57 5324 7021 288 28684 (levels n).d (levels n).c := by
  have ht : PairRank 2345 2979 4676 0 288 26571 81726 := permute_rank rank57 le_rfl
  exact HighScale.large_price_lower57 (n:=n) (w:=w) (x:=2345) (y:=2979) (z:=4676) (k:=288)
    (H:=28684) (r:=26571) (A:=-417451) (B:=81726) (C:=499177) ht shifted (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hn hin

open Slots PeakBoundary in
theorem corner5102 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    (levels n).c < 771225 ∨ (levels n).d < 684488 := by
  choose pos ht hd using fun p => Slots.locate (by decide : 1 ≤ 8) n p
  have he : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have h := price (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr)))
    (JointSlots.input hij hj hbad he (hd 2) (hd 3) (hd 5) (hd 7))
  by_contra! hx
  have hn : price57 5324 7021 288 28684 684488 771225 < 4991770000000 := by decide +kernel
  exact (not_lt_of_ge (h.trans (price57_anti (by decide) hx.2 hx.1))) hn

end Erdos699.Peaks.Eight.Hk.Neighbors.Real57Reserve
