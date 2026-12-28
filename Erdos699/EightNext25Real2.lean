module

public import Erdos699.EightNext25Real
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified three-line estimate for row 25_2

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Real2
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![32213/32000, 1263589/160000, 259/32]
def r : Fin 3 → ℝ := ![32213/32000, 13589/160000, 3/32]
def s : Fin 3 → ℝ := ![217787/32000, 13589/160000, 3/32]
def ρ : Fin 3 → ℝ := ![62509527597/251288000, 8657845341/45357400000, 7123606457/35280768000]
def A : Fin 3 → ℕ := ![725, 3472, 2470]
def W : Fin 4 → ℕ := ![1272, 3946, 4782, 0]
def f : Fin 3 → ℝ := ![69630/100000, 30370/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,140,34961,1982,1795629,1768⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) pole25 W (A i) 140 := by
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

def commonSlope : ℝ := 17432033/10000000
def offset : Fin 3 → ℝ := ![668819/1000000000, 65128/1000000000, 0]

private theorem line0 : intercept plan f 0 ≤ offset 0 ∧ slopeAt plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 32213 32000 663417 663422 by decide +kernel)
  have z1 := log_bounds (show logTest 217787 32000 191778160 191778164 by decide +kernel)
  have z2 := log_bounds (show logTest 223787 32000 194495878 194495883 by decide +kernel)
  have z3 := log_bounds (show logTest 62509527597 251288000 551647453 551647461 by decide +kernel)
  have z4 := log_bounds (show logTest 48741 5000000 (-463067265) (-463067260) by decide +kernel)
  have z5 := log_bounds (show logTest 676259 5000000 (-200061708) (-200061702) by decide +kernel)
  have z6 := log_bounds (show logTest 313759 2500000 (-207542086) (-207542081) by decide +kernel)
  have z7 := log_bounds (show logTest 29 400 (-262416873) (-262416870) by decide +kernel)
  have z8 := log_bounds (show logTest 313759 5000000 (-276856804) (-276856799) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : intercept plan f 1 ≤ offset 1 ∧ slopeAt plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 1263589 160000 206653752 206653757 by decide +kernel)
  have z1 := log_bounds (show logTest 13589 160000 (-246591319) (-246591315) by decide +kernel)
  have z2 := log_bounds (show logTest 16411 160000 (-227722200) (-227722195) by decide +kernel)
  have z3 := log_bounds (show logTest 8657845341 45357400000 (-165610750) (-165610741) by decide +kernel)
  have z4 := log_bounds (show logTest 21259 5000000 (-546041288) (-546041283) by decide +kernel)
  have z5 := log_bounds (show logTest 3450741 5000000 (-37084895) (-37084889) by decide +kernel)
  have z6 := log_bounds (show logTest 1714741 2500000 (-37702871) (-37702865) by decide +kernel)
  have z7 := log_bounds (show logTest 217 625 (-105785431) (-105785428) by decide +kernel)
  have z8 := log_bounds (show logTest 1714741 5000000 (-107017589) (-107017583) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : intercept plan f 2 ≤ offset 2 ∧ slopeAt plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 259 32 209109214 209109217 by decide +kernel)
  have z1 := log_bounds (show logTest 9 32 (-126851134) (-126851131) by decide +kernel)
  have z2 := log_bounds (show logTest 3 32 (-236712363) (-236712360) by decide +kernel)
  have z3 := log_bounds (show logTest 7123606457 35280768000 (-159992392) (-159992384) by decide +kernel)
  have z4 := log_bounds (show logTest 247 500 (-70521978) (-70521974) by decide +kernel)
  have z5 := log_bounds (show logTest 247 1000 (-139836696) (-139836692) by decide +kernel)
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

theorem arch : ArchBound 1272 3946 4782 140 34961 1982 (-936375) := by
  have hA : Budget plan (-936375) := by norm_num [Budget,LinePlan.μ,plan]
  exact @arch_of_valid plan _ valid hA (by decide) (by decide) (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Real2
