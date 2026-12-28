module

public import Erdos699.EightNext25Real
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified three-line estimate for row 25_0

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Real0
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![20377/20000, 1263189/160000, 259/32]
def r : Fin 3 → ℝ := ![20377/20000, 13189/160000, 3/32]
def s : Fin 3 → ℝ := ![135873/20000, 13189/160000, 3/32]
def ρ : Fin 3 → ℝ := ![77836139577/318110000, 34997603303/181117440000, 2250596439/11001730000]
def A : Fin 3 → ℕ := ![735, 3291, 2532]
def W : Fin 4 → ℕ := ![1287, 3823, 4890, 0]
def f : Fin 3 → ℝ := ![70557/100000, 29443/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,125,34863,1988,1788472,1758⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) pole25 W (A i) 125 := by
  fin_cases i
  · refine ⟨1,?_,by decide,?_⟩
    · norm_num [s,q,pole25]
    · norm_num [q,r,pole25,W,A,Fin.sum_univ_four]
  · refine ⟨1,?_,by decide,?_⟩
    · norm_num [s,q,pole25]
    · norm_num [q,r,pole25,W,A,Fin.sum_univ_four]
  · refine ⟨2,?_,by decide,?_⟩
    · norm_num [s,q,pole25]
    · norm_num [q,r,pole25,W,A,Fin.sum_univ_four]

def commonSlope : ℝ := 17404473/10000000
def offset : Fin 3 → ℝ := ![550308/1000000000, 49994/1000000000, 0]

private theorem line0 : intercept plan f 0 ≤ offset 0 ∧ slopeAt plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 20377 20000 1867452 1867456 by decide +kernel)
  have z1 := log_bounds (show logTest 135873 20000 191598833 191598838 by decide +kernel)
  have z2 := log_bounds (show logTest 139623 20000 194321364 194321368 by decide +kernel)
  have z3 := log_bounds (show logTest 77836139577 318110000 549996385 549996393 by decide +kernel)
  have z4 := log_bounds (show logTest 70557 8000000 (-473077595) (-473077590) by decide +kernel)
  have z5 := log_bounds (show logTest 1105443 8000000 (-197919541) (-197919535) by decide +kernel)
  have z6 := log_bounds (show logTest 517443 4000000 (-204515029) (-204515024) by decide +kernel)
  have z7 := log_bounds (show logTest 147 2000 (-261046989) (-261046986) by decide +kernel)
  have z8 := log_bounds (show logTest 517443 8000000 (-273829747) (-273829742) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : intercept plan f 1 ≤ offset 1 ∧ slopeAt plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 1263189 160000 206622091 206622097 by decide +kernel)
  have z1 := log_bounds (show logTest 13189 160000 (-249579069) (-249579064) by decide +kernel)
  have z2 := log_bounds (show logTest 16811 160000 (-225314040) (-225314036) by decide +kernel)
  have z3 := log_bounds (show logTest 34997603303 181117440000 (-164386612) (-164386603) by decide +kernel)
  have z4 := log_bounds (show logTest 29443 8000000 (-560474065) (-560474060) by decide +kernel)
  have z5 := log_bounds (show logTest 5236157 8000000 (-42385374) (-42385368) by decide +kernel)
  have z6 := log_bounds (show logTest 2603357 4000000 (-42949262) (-42949256) by decide +kernel)
  have z7 := log_bounds (show logTest 3291 10000 (-111139364) (-111139360) by decide +kernel)
  have z8 := log_bounds (show logTest 2603357 8000000 (-112263980) (-112263974) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : intercept plan f 2 ≤ offset 2 ∧ slopeAt plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 259 32 209109214 209109217 by decide +kernel)
  have z1 := log_bounds (show logTest 9 32 (-126851134) (-126851131) by decide +kernel)
  have z2 := log_bounds (show logTest 3 32 (-236712363) (-236712360) by decide +kernel)
  have z3 := log_bounds (show logTest 2250596439 11001730000 (-158685731) (-158685723) by decide +kernel)
  have z4 := log_bounds (show logTest 633 1250 (-68042842) (-68042839) by decide +kernel)
  have z5 := log_bounds (show logTest 633 2500 (-137357560) (-137357557) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5]

private theorem lines (i : Fin 3) : intercept plan f i ≤ offset i ∧ slopeAt plan f i ≤ commonSlope := by
  fin_cases i
  · exact line0
  · exact line1
  · exact line2

private theorem shape (i : Fin 3) :
    0 < r i ∧ 0 < ρ i ∧ plan.μ < plan.α i ∧
      r i ^ 2 * plan.μ * (2 * plan.α i - plan.μ) ≤ ρ i ^ 2 * 4 * (plan.α i - plan.μ) ^ 2 ∧
      plan.μ * f i ∈ Set.Icc 0 plan.μ := by
  fin_cases i <;> norm_num [r,ρ,LinePlan.α,LinePlan.μ,A,f,plan,Set.mem_Icc]

theorem valid : Valid plan := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,decay,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,?_,?_,?_,support_of_tangents plan f offset commonSlope shape lines ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [q,plan] at h
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [q,ρ,plan]
  · intro i
    fin_cases i <;> norm_num [ρ,plan]
  · intro i
    fin_cases i <;> norm_num [q,plan]
  · intro i
    fin_cases i <;> norm_num [r,plan]
  · intro i
    fin_cases i <;> norm_num [s,plan]
  · intro i
    fin_cases i <;> norm_num [q,s,plan]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [q,s,plan]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [r,q,pole25,plan]
  · norm_num [Fin.sum_univ_four,plan,W]
  · norm_num [q,plan]
  · norm_num [q,plan]
  · norm_num [Fin.sum_univ_three,offset,commonSlope,LinePlan.μ,plan]

theorem arch : ArchBound 1287 3823 4890 125 34863 1988 (-947701) := by
  have hA : Budget plan (-947701) := by norm_num [Budget,LinePlan.μ,plan]
  exact @arch_of_valid plan _ valid hA (by decide) (by decide) (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Real0
