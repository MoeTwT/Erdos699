module

public import Erdos699.EightNext25Real
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified three-line estimate for row 25_4

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Real4
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![152427/160000, 1264869/160000, 259/32]
def r : Fin 3 → ℝ := ![152427/160000, 14869/160000, 3/32]
def s : Fin 3 → ℝ := ![1097573/160000, 14869/160000, 3/32]
def ρ : Fin 3 → ℝ := ![635523096633/2410480000, 16759494951/91405840000, 34426867063/177990720000]
def A : Fin 3 → ℕ := ![682, 4194, 2336]
def W : Fin 4 → ℕ := ![1205, 4352, 4443, 0]
def f : Fin 3 → ℝ := ![59041/100000, 40959/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,127,35144,1972,1812044,1786⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) pole25 W (A i) 127 := by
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

def commonSlope : ℝ := 17724928/10000000
def offset : Fin 3 → ℝ := ![408507/1000000000, 93792/1000000000, 0]

private theorem line0 : intercept plan f 0 ≤ offset 0 ∧ slopeAt plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 152427 160000 (-4848805) (-4848800) by decide +kernel)
  have z1 := log_bounds (show logTest 1097573 160000 192568282 192568287 by decide +kernel)
  have z2 := log_bounds (show logTest 1127573 160000 195264897 195264903 by decide +kernel)
  have z3 := log_bounds (show logTest 635523096633 2410480000 557462249 557462258 by decide +kernel)
  have z4 := log_bounds (show logTest 7498207 1000000000 (-489309139) (-489309132) by decide +kernel)
  have z5 := log_bounds (show logTest 128901793 1000000000 (-204870450) (-204870442) by decide +kernel)
  have z6 := log_bounds (show logTest 60701793 500000000 (-210863490) (-210863483) by decide +kernel)
  have z7 := log_bounds (show logTest 341 5000 (-268531073) (-268531070) by decide +kernel)
  have z8 := log_bounds (show logTest 60701793 1000000000 (-280178208) (-280178201) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : intercept plan f 1 ≤ offset 1 ∧ slopeAt plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 1264869 160000 206755000 206755005 by decide +kernel)
  have z1 := log_bounds (show logTest 14869 160000 (-237589533) (-237589528) by decide +kernel)
  have z2 := log_bounds (show logTest 15131 160000 (-235842822) (-235842817) by decide +kernel)
  have z3 := log_bounds (show logTest 16759494951 91405840000 (-169634445) (-169634437) by decide +kernel)
  have z4 := log_bounds (show logTest 5201793 1000000000 (-525875194) (-525875187) by decide +kernel)
  have z5 := log_bounds (show logTest 833598207 1000000000 (-18200380) (-18200372) by decide +kernel)
  have z6 := log_bounds (show logTest 414198207 500000000 (-18826352) (-18826344) by decide +kernel)
  have z7 := log_bounds (show logTest 2097 5000 (-86893018) (-86893014) by decide +kernel)
  have z8 := log_bounds (show logTest 414198207 1000000000 (-88141070) (-88141062) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : intercept plan f 2 ≤ offset 2 ∧ slopeAt plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 259 32 209109214 209109217 by decide +kernel)
  have z1 := log_bounds (show logTest 9 32 (-126851134) (-126851131) by decide +kernel)
  have z2 := log_bounds (show logTest 3 32 (-236712363) (-236712360) by decide +kernel)
  have z3 := log_bounds (show logTest 34426867063 177990720000 (-164289418) (-164289409) by decide +kernel)
  have z4 := log_bounds (show logTest 292 625 (-76099786) (-76099783) by decide +kernel)
  have z5 := log_bounds (show logTest 146 625 (-145414504) (-145414501) by decide +kernel)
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

theorem arch : ArchBound 1205 4352 4443 127 35144 1972 (-923546) := by
  have hA : Budget plan (-923546) := by norm_num [Budget,LinePlan.μ,plan]
  exact @arch_of_valid plan _ valid hA (by decide) (by decide) (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Real4
