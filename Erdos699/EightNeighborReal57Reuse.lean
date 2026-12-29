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
namespace Erdos699.Peaks.Eight.Hk.Neighbors.Real57Reuse
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![14113/640000, 61763/640000, 101/1024]
def r : Fin 3 → ℝ := ![14113/640000, 513/640000, 1/1024]
def s : Fin 3 → ℝ := ![47137/640000, 513/640000, 1/1024]
def ρ : Fin 3 → ℝ := ![11677109/4358400, 648993/313676800, 8344293/3812000000]
def A : Fin 3 → ℕ := ![1458, 2507, 2281]
def W : Fin 4 → ℕ := ![2277, 3158, 4565, 0]
def f : Fin 3 → ℝ := ![22309/50000, 27691/50000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,177,29200,11868,5737754,248⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) (scaledPole f57) W (A i) 177 := by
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

def commonSlope : ℝ := 56966203/10000000
def offset : Fin 3 → ℝ := ![42577/100000000, 302291/1000000000, 0]

private theorem line0 : intercept f57 plan f 0 ≤ offset 0 ∧ slopeAt f57 plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 14113 640000 (-381437184) (-381437179) by decide +kernel)
  have z1 := log_bounds (show logTest 47137 640000 (-260840994) (-260840989) by decide +kernel)
  have z2 := log_bounds (show logTest 48387 640000 (-258223702) (-258223697) by decide +kernel)
  have z3 := log_bounds (show logTest 11677109 4358400 98552538 98552544 by decide +kernel)
  have z4 := log_bounds (show logTest 3948693 500000000 (-484122349) (-484122343) by decide +kernel)
  have z5 := log_bounds (show logTest 141851307 500000000 (-125982876) (-125982869) by decide +kernel)
  have z6 := log_bounds (show logTest 68951307 250000000 (-128806039) (-128806032) by decide +kernel)
  have z7 := log_bounds (show logTest 729 5000 (-192551948) (-192551944) by decide +kernel)
  have z8 := log_bounds (show logTest 68951307 500000000 (-198120757) (-198120750) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,scaledPole,realPole,f57,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : intercept f57 plan f 1 ≤ offset 1 ∧ slopeAt f57 plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 61763 640000 (-233816372) (-233816367) by decide +kernel)
  have z1 := log_bounds (show logTest 513 640000 (-712894763) (-712894759) by decide +kernel)
  have z2 := log_bounds (show logTest 737 640000 (-676663558) (-676663554) by decide +kernel)
  have z3 := log_bounds (show logTest 648993 313676800 (-618069654) (-618069647) by decide +kernel)
  have z4 := log_bounds (show logTest 4901307 500000000 (-462510623) (-462510616) by decide +kernel)
  have z5 := log_bounds (show logTest 245798693 500000000 (-71009525) (-71009518) by decide +kernel)
  have z6 := log_bounds (show logTest 120448693 250000000 (-73023707) (-73023700) by decide +kernel)
  have z7 := log_bounds (show logTest 2507 10000 (-138349829) (-138349825) by decide +kernel)
  have z8 := log_bounds (show logTest 120448693 500000000 (-142338425) (-142338418) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,scaledPole,realPole,f57,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : intercept f57 plan f 2 ≤ offset 2 ∧ slopeAt f57 plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 101 1024 (-231635131) (-231635127) by decide +kernel)
  have z1 := log_bounds (show logTest 3 1024 (-583285953) (-583285950) by decide +kernel)
  have z2 := log_bounds (show logTest 1 1024 (-693147182) (-693147179) by decide +kernel)
  have z3 := log_bounds (show logTest 8344293 3812000000 (-612433147) (-612433140) by decide +kernel)
  have z4 := log_bounds (show logTest 2281 5000 (-78482399) (-78482395) by decide +kernel)
  have z5 := log_bounds (show logTest 2281 10000 (-147797117) (-147797113) by decide +kernel)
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

theorem arch : ArchBound f57 2277 3158 4565 177 29200 11868 (-389904) := by
  have hA : Budget plan (-389904) := by norm_num [Budget,LinePlan.μ,plan]
  exact @arch_of_valid f57 plan _ valid hA (by decide) (by decide) (by decide)

end Erdos699.Peaks.Eight.Hk.Neighbors.Real57Reuse
