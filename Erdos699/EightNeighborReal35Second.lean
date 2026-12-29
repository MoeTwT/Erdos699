module

public import Erdos699.EightNeighborReal
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified three-line estimate for poles 4374 and 4375

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors.Real35Second
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![11500863/5120000, 43743849/5120000, 8751/1024]
def r : Fin 3 → ℝ := ![11500863/5120000, 3849/5120000, 1/1024]
def s : Fin 3 → ℝ := ![32239137/5120000, 3849/5120000, 1/1024]
def ρ : Fin 3 → ℝ := ![19258697920983/1057280000, 19974529827/9174510080000, 39962875743/18342676480000]
def A : Fin 3 → ℕ := ![1762, 2146, 2264]
def W : Fin 4 → ℕ := ![2629, 2837, 4534, 0]
def f : Fin 3 → ℝ := ![1237/2000, 763/2000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,160,60177,5759,4457871,1047⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) (scaledPole f35) W (A i) 160 := by
  fin_cases i
  · refine ⟨1,?_,by decide,?_⟩
    · norm_num [s,q,scaledPole,realPole,f35]
    · norm_num [q,r,scaledPole,realPole,f35,W,A,Fin.sum_univ_four]
  · refine ⟨1,?_,by decide,?_⟩
    · norm_num [s,q,scaledPole,realPole,f35]
    · norm_num [q,r,scaledPole,realPole,f35,W,A,Fin.sum_univ_four]
  · refine ⟨2,?_,by decide,?_⟩
    · norm_num [s,q,scaledPole,realPole,f35]
    · norm_num [q,r,scaledPole,realPole,f35,W,A,Fin.sum_univ_four]

def commonSlope : ℝ := 43825151/10000000
def offset : Fin 3 → ℝ := ![539027/500000000, 25527/200000000, 0]

private theorem line0 : intercept f35 plan f 0 ≤ offset 0 ∧ slopeAt f35 plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 11500863 5120000 80926761 80926767 by decide +kernel)
  have z1 := log_bounds (show logTest 32239137 5120000 184002668 184002674 by decide +kernel)
  have z2 := log_bounds (show logTest 32249137 5120000 184033681 184033688 by decide +kernel)
  have z3 := log_bounds (show logTest 19258697920983 1057280000 981001846 981001855 by decide +kernel)
  have z4 := log_bounds (show logTest 1237 125000 (-461562466) (-461562462) by decide +kernel)
  have z5 := log_bounds (show logTest 42813 125000 (-107147197) (-107147192) by decide +kernel)
  have z6 := log_bounds (show logTest 5197 15625 (-110079068) (-110079064) by decide +kernel)
  have z7 := log_bounds (show logTest 881 5000 (-173613558) (-173613555) by decide +kernel)
  have z8 := log_bounds (show logTest 5197 31250 (-179393786) (-179393782) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,scaledPole,realPole,f35,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : intercept f35 plan f 1 ≤ offset 1 ∧ slopeAt f35 plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 43743849 5120000 214519654 214519660 by decide +kernel)
  have z1 := log_bounds (show logTest 3849 5120000 (-719309637) (-719309632) by decide +kernel)
  have z2 := log_bounds (show logTest 6151 5120000 (-672429507) (-672429502) by decide +kernel)
  have z3 := log_bounds (show logTest 19974529827 9174510080000 (-612972637) (-612972628) by decide +kernel)
  have z4 := log_bounds (show logTest 763 125000 (-509881100) (-509881096) by decide +kernel)
  have z5 := log_bounds (show logTest 52887 125000 (-86015620) (-86015615) by decide +kernel)
  have z6 := log_bounds (show logTest 13031 31250 (-87468826) (-87468822) by decide +kernel)
  have z7 := log_bounds (show logTest 1073 5000 (-153897947) (-153897943) by decide +kernel)
  have z8 := log_bounds (show logTest 13031 62500 (-156783545) (-156783540) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,scaledPole,realPole,f35,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : intercept f35 plan f 2 ≤ offset 2 ∧ slopeAt f35 plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 8751 1024 214545143 214545147 by decide +kernel)
  have z1 := log_bounds (show logTest 3 1024 (-583285953) (-583285950) by decide +kernel)
  have z2 := log_bounds (show logTest 1 1024 (-693147182) (-693147179) by decide +kernel)
  have z3 := log_bounds (show logTest 39962875743 18342676480000 (-612903480) (-612903471) by decide +kernel)
  have z4 := log_bounds (show logTest 283 625 (-79230477) (-79230473) by decide +kernel)
  have z5 := log_bounds (show logTest 283 1250 (-148545195) (-148545191) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,scaledPole,realPole,f35,W,f,plan,Fin.sum_univ_four] at *
  linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5]

private theorem lines (i : Fin 3) : intercept f35 plan f i ≤ offset i ∧ slopeAt f35 plan f i ≤ commonSlope := by
  fin_cases i
  · exact line0
  · exact line1
  · exact line2

private theorem shape (i : Fin 3) :
    0 < r i ∧ 0 < ρ i ∧ plan.μ < plan.α i ∧
      r i ^ 2 * plan.μ * (2 * plan.α i - plan.μ) ≤ ρ i ^ 2 * 4 * (plan.α i - plan.μ) ^ 2 ∧
      plan.μ * f i ∈ Set.Icc 0 plan.μ := by
  fin_cases i <;> norm_num [r,ρ,LinePlan.α,LinePlan.μ,A,f,plan,Set.mem_Icc]

theorem valid : Valid f35 plan := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,decay,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,?_,?_,?_,support_of_tangents f35 plan f offset commonSlope shape lines ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [q,plan] at h
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [q,ρ,plan]
  · intro i
    fin_cases i <;> norm_num [ρ,plan]
  · intro i
    fin_cases i <;> norm_num [q,plan,scaledPole,realPole,f35]
  · intro i
    fin_cases i <;> norm_num [r,plan]
  · intro i
    fin_cases i <;> norm_num [s,plan]
  · intro i
    fin_cases i <;> norm_num [q,s,plan]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [q,s,plan]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [r,q,scaledPole,realPole,f35,plan]
  · norm_num [Fin.sum_univ_four,plan,W]
  · norm_num [q,plan,scaledPole,realPole,f35]
  · norm_num [q,plan,scaledPole,realPole,f35]
  · norm_num [Fin.sum_univ_three,offset,commonSlope,LinePlan.μ,plan]

theorem arch : ArchBound f35 2629 2837 4534 160 60177 5759 (-1679593) := by
  have hA : Budget plan (-1679593) := by norm_num [Budget,LinePlan.μ,plan]
  exact @arch_of_valid f35 plan _ valid hA (by decide) (by decide) (by decide)

end Erdos699.Peaks.Eight.Hk.Neighbors.Real35Second
