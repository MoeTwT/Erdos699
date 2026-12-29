module

public import Erdos699.EightNeighborReal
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
namespace Erdos699.Peaks.Eight.Hk.Neighbors.Real57Third
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![27857/1280000, 247357/2560000, 101/1024]
def r : Fin 3 → ℝ := ![27857/1280000, 2357/2560000, 1/1024]
def s : Fin 3 → ℝ := ![94643/1280000, 2357/2560000, 1/1024]
def ρ : Fin 3 → ℝ := ![18856329699/6583040000, 985619949/503772160000, 506035199/245303040000]
def A : Fin 3 → ℕ := ![1402, 2890, 1692]
def W : Fin 4 → ℕ := ![2250, 3642, 4108, 0]
def f : Fin 3 → ℝ := ![47129/100000, 52871/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,564,28000,12377,5499857,228⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) (scaledPole f57) W (A i) 564 := by
  fin_cases i
  · refine ⟨1,?_,by decide,?_⟩
    · norm_num [s,q,scaledPole,realPole,f57]
    · norm_num [q,r,scaledPole,realPole,f57,W,A,Fin.sum_univ_four]
  · refine ⟨1,?_,by decide,?_⟩
    · norm_num [s,q,scaledPole,realPole,f57]
    · norm_num [q,r,scaledPole,realPole,f57,W,A,Fin.sum_univ_four]
  · refine ⟨2,?_,by decide,?_⟩
    · norm_num [s,q,scaledPole,realPole,f57]
    · norm_num [q,r,scaledPole,realPole,f57,W,A,Fin.sum_univ_four]

def commonSlope : ℝ := 53837932/10000000
def offset : Fin 3 → ℝ := ![4383547/1000000000, 54061/25000000, 0]

private theorem line0 : intercept f57 plan f 0 ≤ offset 0 ∧ slopeAt f57 plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 27857 1280000 (-382753110) (-382753105) by decide +kernel)
  have z1 := log_bounds (show logTest 94643 1280000 (-260450346) (-260450341) by decide +kernel)
  have z2 := log_bounds (show logTest 97143 1280000 (-257843126) (-257843121) by decide +kernel)
  have z3 := log_bounds (show logTest 18856329699 6583040000 105235197 105235205 by decide +kernel)
  have z4 := log_bounds (show logTest 6645189 250000000 (-362756782) (-362756775) by decide +kernel)
  have z5 := log_bounds (show logTest 63454811 250000000 (-137113294) (-137113287) by decide +kernel)
  have z6 := log_bounds (show logTest 28404811 125000000 (-148175524) (-148175517) by decide +kernel)
  have z7 := log_bounds (show logTest 701 5000 (-196468532) (-196468528) by decide +kernel)
  have z8 := log_bounds (show logTest 28404811 250000000 (-217490242) (-217490235) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,scaledPole,realPole,f57,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : intercept f57 plan f 1 ≤ offset 1 ∧ slopeAt f57 plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 247357 2560000 (-233692993) (-233692987) by decide +kernel)
  have z1 := log_bounds (show logTest 2357 2560000 (-699037294) (-699037289) by decide +kernel)
  have z2 := log_bounds (show logTest 2643 2560000 (-687584793) (-687584788) by decide +kernel)
  have z3 := log_bounds (show logTest 985619949 503772160000 (-623660859) (-623660851) by decide +kernel)
  have z4 := log_bounds (show logTest 7454811 250000000 (-351260135) (-351260129) by decide +kernel)
  have z5 := log_bounds (show logTest 137045189 250000000 (-60115023) (-60115016) by decide +kernel)
  have z6 := log_bounds (show logTest 64795189 125000000 (-65708241) (-65708235) by decide +kernel)
  have z7 := log_bounds (show logTest 289 1000 (-124132861) (-124132857) by decide +kernel)
  have z8 := log_bounds (show logTest 64795189 250000000 (-135022960) (-135022953) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,scaledPole,realPole,f57,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : intercept f57 plan f 2 ≤ offset 2 ∧ slopeAt f57 plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 101 1024 (-231635131) (-231635127) by decide +kernel)
  have z1 := log_bounds (show logTest 3 1024 (-583285953) (-583285950) by decide +kernel)
  have z2 := log_bounds (show logTest 1 1024 (-693147182) (-693147179) by decide +kernel)
  have z3 := log_bounds (show logTest 506035199 245303040000 (-618364343) (-618364335) by decide +kernel)
  have z4 := log_bounds (show logTest 423 1250 (-108352667) (-108352663) by decide +kernel)
  have z5 := log_bounds (show logTest 423 2500 (-177667385) (-177667381) by decide +kernel)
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

theorem arch : ArchBound f57 2250 3642 4108 564 28000 12377 (-386398) := by
  have hA : Budget plan (-386398) := by norm_num [Budget,LinePlan.μ,plan]
  exact @arch_of_valid f57 plan _ valid hA (by decide) (by decide) (by decide)

end Erdos699.Peaks.Eight.Hk.Neighbors.Real57Third
