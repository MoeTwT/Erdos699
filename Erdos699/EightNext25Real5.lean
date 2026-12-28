module

public import Erdos699.EightNext25Real
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified three-line estimate for row 25_5

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Real5
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![80293/80000, 126337/16000, 259/32]
def r : Fin 3 → ℝ := ![80293/80000, 1337/16000, 3/32]
def s : Fin 3 → ℝ := ![544707/80000, 1337/16000, 3/32]
def ρ : Fin 3 → ℝ := ![9773543817/39537500, 54501653/283603500, 1794075741/8822272000]
def A : Fin 3 → ℕ := ![723, 3381, 2512]
def W : Fin 4 → ℕ := ![1268, 3884, 4848, 0]
def f : Fin 3 → ℝ := ![70540/100000, 29460/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,127,34996,1980,1798099,1772⟩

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

def commonSlope : ℝ := 17492939/10000000
def offset : Fin 3 → ℝ := ![568347/1000000000, 51475/1000000000, 0]

private theorem line0 : intercept plan f 0 ≤ offset 0 ∧ slopeAt plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 80293 80000 365579 365583 by decide +kernel)
  have z1 := log_bounds (show logTest 544707 80000 191822138 191822143 by decide +kernel)
  have z2 := log_bounds (show logTest 559707 80000 194538677 194538682 by decide +kernel)
  have z3 := log_bounds (show logTest 9773543817 39537500 551018478 551018485 by decide +kernel)
  have z4 := log_bounds (show logTest 447929 50000000 (-471514357) (-471514352) by decide +kernel)
  have z5 := log_bounds (show logTest 6782071 50000000 (-199774052) (-199774046) by decide +kernel)
  have z6 := log_bounds (show logTest 3167071 25000000 (-206606867) (-206606861) by decide +kernel)
  have z7 := log_bounds (show logTest 723 10000 (-262693117) (-262693113) by decide +kernel)
  have z8 := log_bounds (show logTest 3167071 50000000 (-275921585) (-275921579) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : intercept plan f 1 ≤ offset 1 ∧ slopeAt plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 126337 16000 206636419 206636424 by decide +kernel)
  have z1 := log_bounds (show logTest 1337 16000 (-248216044) (-248216040) by decide +kernel)
  have z2 := log_bounds (show logTest 1663 16000 (-226396554) (-226396550) by decide +kernel)
  have z3 := log_bounds (show logTest 54501653 283603500 (-164934614) (-164934607) by decide +kernel)
  have z4 := log_bounds (show logTest 187071 50000000 (-558829009) (-558829003) by decide +kernel)
  have z5 := log_bounds (show logTest 33622929 50000000 (-39681479) (-39681473) by decide +kernel)
  have z6 := log_bounds (show logTest 16717929 25000000 (-40239412) (-40239406) by decide +kernel)
  have z7 := log_bounds (show logTest 3381 10000 (-108441359) (-108441355) by decide +kernel)
  have z8 := log_bounds (show logTest 16717929 50000000 (-109554130) (-109554124) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : intercept plan f 2 ≤ offset 2 ∧ slopeAt plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 259 32 209109214 209109217 by decide +kernel)
  have z1 := log_bounds (show logTest 9 32 (-126851134) (-126851131) by decide +kernel)
  have z2 := log_bounds (show logTest 3 32 (-236712363) (-236712360) by decide +kernel)
  have z3 := log_bounds (show logTest 1794075741 8822272000 (-159278949) (-159278941) by decide +kernel)
  have z4 := log_bounds (show logTest 314 625 (-68835868) (-68835865) by decide +kernel)
  have z5 := log_bounds (show logTest 157 625 (-138150586) (-138150583) by decide +kernel)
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

theorem arch : ArchBound 1268 3884 4848 127 34996 1980 (-937505) := by
  have hA : Budget plan (-937505) := by norm_num [Budget,LinePlan.μ,plan]
  exact @arch_of_valid plan _ valid hA (by decide) (by decide) (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Real5
