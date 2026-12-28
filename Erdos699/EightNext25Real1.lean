module

public import Erdos699.EightNext25Real
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified three-line estimate for row 25_1

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Real1
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![151911/160000, 1263899/160000, 259/32]
def r : Fin 3 → ℝ := ![151911/160000, 13899/160000, 3/32]
def s : Fin 3 → ℝ := ![1098089/160000, 13899/160000, 3/32]
def ρ : Fin 3 → ℝ := ![317775312733/1244040000, 8645984697/45723560000, 35551210989/177918080000]
def A : Fin 3 → ℕ := ![680, 3735, 2529]
def W : Fin 4 → ℕ := ![1200, 4070, 4730, 0]
def f : Fin 3 → ℝ := ![63655/100000, 36345/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,62,35325,1962,1825702,1805⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) pole25 W (A i) 62 := by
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

def commonSlope : ℝ := 18034261/10000000
def offset : Fin 3 → ℝ := ![118143/1000000000, 19965/1000000000, 0]

private theorem line0 : intercept plan f 0 ≤ offset 0 ∧ slopeAt plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 151911 160000 (-5187902) (-5187897) by decide +kernel)
  have z1 := log_bounds (show logTest 1098089 160000 192615284 192615289 by decide +kernel)
  have z2 := log_bounds (show logTest 1128089 160000 195310649 195310654 by decide +kernel)
  have z3 := log_bounds (show logTest 317775312733 1244040000 554298038 554298046 by decide +kernel)
  have z4 := log_bounds (show logTest 394661 100000000 (-553489833) (-553489827) by decide +kernel)
  have z5 := log_bounds (show logTest 13205339 100000000 (-202454900) (-202454894) by decide +kernel)
  have z6 := log_bounds (show logTest 6405339 50000000 (-205489118) (-205489111) by decide +kernel)
  have z7 := log_bounds (show logTest 17 250 (-268824759) (-268824756) by decide +kernel)
  have z8 := log_bounds (show logTest 6405339 100000000 (-274803836) (-274803829) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : intercept plan f 1 ≤ offset 1 ∧ slopeAt plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 1263899 160000 206678283 206678288 by decide +kernel)
  have z1 := log_bounds (show logTest 13899 160000 (-244335694) (-244335690) by decide +kernel)
  have z2 := log_bounds (show logTest 16101 160000 (-229629246) (-229629241) by decide +kernel)
  have z3 := log_bounds (show logTest 8645984697 45723560000 (-166551873) (-166551864) by decide +kernel)
  have z4 := log_bounds (show logTest 225339 100000000 (-609531956) (-609531950) by decide +kernel)
  have z5 := log_bounds (show logTest 74474661 100000000 (-29471127) (-29471120) by decide +kernel)
  have z6 := log_bounds (show logTest 37124661 50000000 (-29774157) (-29774151) by decide +kernel)
  have z7 := log_bounds (show logTest 747 2000 (-98483729) (-98483725) by decide +kernel)
  have z8 := log_bounds (show logTest 37124661 100000000 (-99088875) (-99088869) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : intercept plan f 2 ≤ offset 2 ∧ slopeAt plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 259 32 209109214 209109217 by decide +kernel)
  have z1 := log_bounds (show logTest 9 32 (-126851134) (-126851131) by decide +kernel)
  have z2 := log_bounds (show logTest 3 32 (-236712363) (-236712360) by decide +kernel)
  have z3 := log_bounds (show logTest 35551210989 177918080000 (-161034904) (-161034896) by decide +kernel)
  have z4 := log_bounds (show logTest 2529 5000 (-68161396) (-68161393) by decide +kernel)
  have z5 := log_bounds (show logTest 2529 10000 (-137476115) (-137476111) by decide +kernel)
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

theorem arch : ArchBound 1200 4070 4730 62 35325 1962 (-927891) := by
  have hA : Budget plan (-927891) := by norm_num [Budget,LinePlan.μ,plan]
  exact @arch_of_valid plan _ valid hA (by decide) (by decide) (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Real1
