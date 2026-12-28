module

public import Erdos699.EightNext25Cut
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-line estimate for placement 0162, parameter 53

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Real0162x53
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![77553/80000, 631309/80000, 259/32]
def r : Fin 3 → ℝ := ![77553/80000, 6309/80000, 3/32]
def s : Fin 3 → ℝ := ![547447/80000, 6309/80000, 3/32]
def ρ : Fin 3 → ℝ := ![11271841819/46260000, 320209407/1628420000, 1318287411/6328640000]
def A : Fin 3 → ℕ := ![694, 3058, 2625]
def W : Fin 4 → ℕ := ![1224, 3684, 5092, 0]
def f : Fin 3 → ℝ := ![63131/100000, 36869/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,125,35035,1978,1799103,1775⟩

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

def commonSlope : ℝ := 17573601/10000000
def offset : Fin 3 → ℝ := ![445297/1000000000, 76481/1000000000, 0]

private theorem line0 : intercept plan f 0 ≤ offset 0 ∧ slopeAt plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 77553 80000 (-3106508) (-3106504) by decide +kernel)
  have z1 := log_bounds (show logTest 547447 80000 192323899 192323904 by decide +kernel)
  have z2 := log_bounds (show logTest 562447 80000 195027025 195027030 by decide +kernel)
  have z3 := log_bounds (show logTest 11271841819 46260000 549578533 549578540 by decide +kernel)
  have z4 := log_bounds (show logTest 63131 8000000 (-484198491) (-484198486) by decide +kernel)
  have z5 := log_bounds (show logTest 1047269 8000000 (-203325575) (-203325569) by decide +kernel)
  have z6 := log_bounds (show logTest 492069 4000000 (-209543072) (-209543066) by decide +kernel)
  have z7 := log_bounds (show logTest 347 5000 (-266786843) (-266786839) by decide +kernel)
  have z8 := log_bounds (show logTest 492069 8000000 (-278857790) (-278857784) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : intercept plan f 1 ≤ offset 1 ∧ slopeAt plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 631309 80000 206576878 206576883 by decide +kernel)
  have z1 := log_bounds (show logTest 6309 80000 (-254004947) (-254004943) by decide +kernel)
  have z2 := log_bounds (show logTest 8691 80000 (-221973865) (-221973860) by decide +kernel)
  have z3 := log_bounds (show logTest 320209407 1628420000 (-162639036) (-162639028) by decide +kernel)
  have z4 := log_bounds (show logTest 36869 8000000 (-537982576) (-537982570) by decide +kernel)
  have z5 := log_bounds (show logTest 4855931 8000000 (-49924073) (-49924067) by decide +kernel)
  have z6 := log_bounds (show logTest 2409531 4000000 (-50686227) (-50686221) by decide +kernel)
  have z7 := log_bounds (show logTest 1529 5000 (-118482400) (-118482396) by decide +kernel)
  have z8 := log_bounds (show logTest 2409531 8000000 (-120000945) (-120000939) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : intercept plan f 2 ≤ offset 2 ∧ slopeAt plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 259 32 209109214 209109217 by decide +kernel)
  have z1 := log_bounds (show logTest 9 32 (-126851134) (-126851131) by decide +kernel)
  have z2 := log_bounds (show logTest 3 32 (-236712363) (-236712360) by decide +kernel)
  have z3 := log_bounds (show logTest 1318287411 6328640000 (-156875192) (-156875184) by decide +kernel)
  have z4 := log_bounds (show logTest 21 40 (-64435703) (-64435700) by decide +kernel)
  have z5 := log_bounds (show logTest 21 80 (-133750421) (-133750418) by decide +kernel)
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

theorem arch : ArchBound 1224 3684 5092 125 35035 1978 (-937053) := by
  have hA : Budget plan (-937053) := by norm_num [Budget,LinePlan.μ,plan]
  exact @arch_of_valid plan _ valid hA (by decide) (by decide) (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Real0162x53

namespace Erdos699.Peaks.Eight.Ord0162
open Nine FourPoint Hk Hk.Next25 Erdos699.Peaks.Eight.Hk.Next25.Real0162x53
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

theorem price53 {n : ℕ} {w : Quad}
    (hrank : PairRank 1224 3684 5092 0 125 1978 34102)
    (hin : JointSlots.Input n w) :
    207450000000 ≤ price25 6316 4908 125 35035 (levels n).a (levels n).c := by
  have hp := price_lower25 (x:=1224) (y:=3684) (z:=5092) (k:=125) (r:=1978) (H:=35035)
    (n:=n) (w:=w) (A:=(-937053)) (B:=34102) (C:=20745) (G:=950410) hrank (@arch)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) hin
  norm_num at hp
  exact hp

end Erdos699.Peaks.Eight.Ord0162
