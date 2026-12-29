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
namespace Erdos699.Peaks.Eight.Hk.Neighbors.Real57Fourth
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![115307/5120000, 24711/256000, 101/1024]
def r : Fin 3 → ℝ := ![115307/5120000, 211/256000, 1/1024]
def s : Fin 3 → ℝ := ![374693/5120000, 211/256000, 1/1024]
def ρ : Fin 3 → ℝ := ![147659743709/55193600000, 204234107/99761408000, 210044527/97001728000]
def A : Fin 3 → ℕ := ![1498, 2618, 2222]
def W : Fin 4 → ℕ := ![2326, 3227, 4447, 0]
def f : Fin 3 → ℝ := ![28159/50000, 21841/50000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,180,29327,11817,5736144,250⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) (scaledPole f57) W (A i) 180 := by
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

def commonSlope : ℝ := 56868324/10000000
def offset : Fin 3 → ℝ := ![687043/1000000000, 200559/1000000000, 0]

private theorem line0 : intercept f57 plan f 0 ≤ offset 0 ∧ slopeAt f57 plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 115307 5120000 (-379331161) (-379331155) by decide +kernel)
  have z1 := log_bounds (show logTest 374693 5120000 (-261480272) (-261480266) by decide +kernel)
  have z2 := log_bounds (show logTest 384693 5120000 (-258846413) (-258846408) by decide +kernel)
  have z3 := log_bounds (show logTest 147659743709 55193600000 98406355 98406364 by decide +kernel)
  have z4 := log_bounds (show logTest 253431 25000000 (-459153954) (-459153948) by decide +kernel)
  have z5 := log_bounds (show logTest 7236569 25000000 (-123972866) (-123972859) by decide +kernel)
  have z6 := log_bounds (show logTest 3491569 12500000 (-127537747) (-127537741) by decide +kernel)
  have z7 := log_bounds (show logTest 749 5000 (-189845422) (-189845419) by decide +kernel)
  have z8 := log_bounds (show logTest 3491569 25000000 (-196852465) (-196852459) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,scaledPole,realPole,f57,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : intercept f57 plan f 1 ≤ offset 1 ∧ slopeAt f57 plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 24711 256000 (-233792898) (-233792893) by decide +kernel)
  have z1 := log_bounds (show logTest 211 256000 (-710107461) (-710107457) by decide +kernel)
  have z2 := log_bounds (show logTest 289 256000 (-678650605) (-678650601) by decide +kernel)
  have z3 := log_bounds (show logTest 204234107 99761408000 (-619126981) (-619126973) by decide +kernel)
  have z4 := log_bounds (show logTest 196569 25000000 (-484561762) (-484561756) by decide +kernel)
  have z5 := log_bounds (show logTest 12893431 25000000 (-66215790) (-66215784) by decide +kernel)
  have z6 := log_bounds (show logTest 6348431 12500000 (-67752098) (-67752092) by decide +kernel)
  have z7 := log_bounds (show logTest 1309 5000 (-134017444) (-134017441) by decide +kernel)
  have z8 := log_bounds (show logTest 6348431 25000000 (-137066816) (-137066810) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,scaledPole,realPole,f57,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : intercept f57 plan f 2 ≤ offset 2 ∧ slopeAt f57 plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 101 1024 (-231635131) (-231635127) by decide +kernel)
  have z1 := log_bounds (show logTest 3 1024 (-583285953) (-583285950) by decide +kernel)
  have z2 := log_bounds (show logTest 1 1024 (-693147182) (-693147179) by decide +kernel)
  have z3 := log_bounds (show logTest 210044527 97001728000 (-613516457) (-613516449) by decide +kernel)
  have z4 := log_bounds (show logTest 1111 2500 (-81103024) (-81103020) by decide +kernel)
  have z5 := log_bounds (show logTest 1111 5000 (-150417742) (-150417738) by decide +kernel)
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

theorem arch : ArchBound f57 2326 3227 4447 180 29327 11817 (-389640) := by
  have hA : Budget plan (-389640) := by norm_num [Budget,LinePlan.μ,plan]
  exact @arch_of_valid f57 plan _ valid hA (by decide) (by decide) (by decide)

end Erdos699.Peaks.Eight.Hk.Neighbors.Real57Fourth
