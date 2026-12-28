module

public import Erdos699.EightNext25Real
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified three-line estimate for row 25_3

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Real3
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![156981/160000, 315707/40000, 259/32]
def r : Fin 3 → ℝ := ![156981/160000, 3207/40000, 3/32]
def s : Fin 3 → ℝ := ![1093019/160000, 3207/40000, 3/32]
def ρ : Fin 3 → ℝ := ![1258474897093/5147520000, 8894327421/45520760000, 9153086817/44233880000]
def A : Fin 3 → ℕ := ![704, 3145, 2593]
def W : Fin 4 → ℕ := ![1239, 3739, 5022, 0]
def f : Fin 3 → ℝ := ![61453/100000, 38547/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,125,34913,1985,1791665,1763⟩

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

def commonSlope : ℝ := 17512107/10000000
def offset : Fin 3 → ℝ := ![422796/1000000000, 82875/1000000000, 0]

private theorem line0 : intercept plan f 0 ≤ offset 0 ∧ slopeAt plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 156981 160000 (-1904906) (-1904901) by decide +kernel)
  have z1 := log_bounds (show logTest 1093019 160000 192152503 192152508 by decide +kernel)
  have z2 := log_bounds (show logTest 1123019 160000 194860203 194860209 by decide +kernel)
  have z3 := log_bounds (show logTest 1258474897093 5147520000 549914078 549914086 by decide +kernel)
  have z4 := log_bounds (show logTest 61453 8000000 (-486892419) (-486892414) by decide +kernel)
  have z5 := log_bounds (show logTest 1064947 8000000 (-201651654) (-201651648) by decide +kernel)
  have z6 := log_bounds (show logTest 501747 4000000 (-207595366) (-207595360) by decide +kernel)
  have z7 := log_bounds (show logTest 44 625 (-265356203) (-265356200) by decide +kernel)
  have z8 := log_bounds (show logTest 501747 8000000 (-276910084) (-276910078) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : intercept plan f 1 ≤ offset 1 ∧ slopeAt plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 315707 40000 206593509 206593514 by decide +kernel)
  have z1 := log_bounds (show logTest 3207 40000 (-252354355) (-252354351) by decide +kernel)
  have z2 := log_bounds (show logTest 4293 40000 (-223189369) (-223189364) by decide +kernel)
  have z3 := log_bounds (show logTest 8894327421 45520760000 (-163275482) (-163275474) by decide +kernel)
  have z4 := log_bounds (show logTest 38547 8000000 (-533531857) (-533531852) by decide +kernel)
  have z5 := log_bounds (show logTest 4993453 8000000 (-47131392) (-47131386) by decide +kernel)
  have z6 := log_bounds (show logTest 2477453 4000000 (-47906337) (-47906331) by decide +kernel)
  have z7 := log_bounds (show logTest 629 2000 (-115677122) (-115677118) by decide +kernel)
  have z8 := log_bounds (show logTest 2477453 8000000 (-117221055) (-117221049) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : intercept plan f 2 ≤ offset 2 ∧ slopeAt plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 259 32 209109214 209109217 by decide +kernel)
  have z1 := log_bounds (show logTest 9 32 (-126851134) (-126851131) by decide +kernel)
  have z2 := log_bounds (show logTest 3 32 (-236712363) (-236712360) by decide +kernel)
  have z3 := log_bounds (show logTest 9153086817 44233880000 (-157539987) (-157539979) by decide +kernel)
  have z4 := log_bounds (show logTest 2593 5000 (-65662242) (-65662239) by decide +kernel)
  have z5 := log_bounds (show logTest 2593 10000 (-134976961) (-134976957) by decide +kernel)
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

theorem arch : ArchBound 1239 3739 5022 125 34913 1985 (-944503) := by
  have hA : Budget plan (-944503) := by norm_num [Budget,LinePlan.μ,plan]
  exact @arch_of_valid plan _ valid hA (by decide) (by decide) (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Real3
