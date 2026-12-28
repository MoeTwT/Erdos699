module

public import Erdos699.EightNext25Cut
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-line estimate for placement 0162, parameter 55

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Real0162x55
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![39087/40000, 157853/20000, 259/32]
def r : Fin 3 → ℝ := ![39087/40000, 1603/20000, 3/32]
def s : Fin 3 → ℝ := ![273413/40000, 1603/20000, 3/32]
def ρ : Fin 3 → ℝ := ![78743194397/321760000, 556280809/2846630000, 572457293/2766190000]
def A : Fin 3 → ℕ := ![701, 3144, 2594]
def W : Fin 4 → ℕ := ![1234, 3740, 5026, 0]
def f : Fin 3 → ℝ := ![31453/50000, 18547/50000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,126,34981,1981,1796053,1770⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) pole25 W (A i) 126 := by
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

def commonSlope : ℝ := 17541850/10000000
def offset : Fin 3 → ℝ := ![449203/1000000000, 3133/40000000, 0]

private theorem line0 : intercept plan f 0 ≤ offset 0 ∧ slopeAt plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 39087 40000 (-2308955) (-2308950) by decide +kernel)
  have z1 := log_bounds (show logTest 273413 40000 192210400 192210404 by decide +kernel)
  have z2 := log_bounds (show logTest 280913 40000 194916553 194916558 by decide +kernel)
  have z3 := log_bounds (show logTest 78743194397 321760000 550014116 550014124 by decide +kernel)
  have z4 := log_bounds (show logTest 1981539 250000000 (-483758714) (-483758707) by decide +kernel)
  have z5 := log_bounds (show logTest 33068461 250000000 (-202288096) (-202288089) by decide +kernel)
  have z6 := log_bounds (show logTest 15543461 125000000 (-208467373) (-208467367) by decide +kernel)
  have z7 := log_bounds (show logTest 701 10000 (-265783250) (-265783246) by decide +kernel)
  have z8 := log_bounds (show logTest 15543461 250000000 (-277782091) (-277782085) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : intercept plan f 1 ≤ offset 1 ∧ slopeAt plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 157853 20000 206593192 206593197 by decide +kernel)
  have z1 := log_bounds (show logTest 1603 20000 (-252385542) (-252385538) by decide +kernel)
  have z2 := log_bounds (show logTest 2147 20000 (-223166077) (-223166073) by decide +kernel)
  have z3 := log_bounds (show logTest 556280809 2846630000 (-163261794) (-163261786) by decide +kernel)
  have z4 := log_bounds (show logTest 1168461 250000000 (-536577345) (-536577339) by decide +kernel)
  have z5 := log_bounds (show logTest 156031539 250000000 (-47140279) (-47140272) by decide +kernel)
  have z6 := log_bounds (show logTest 77431539 125000000 (-47891959) (-47891953) by decide +kernel)
  have z7 := log_bounds (show logTest 393 1250 (-115708923) (-115708920) by decide +kernel)
  have z8 := log_bounds (show logTest 77431539 250000000 (-117206678) (-117206671) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : intercept plan f 2 ≤ offset 2 ∧ slopeAt plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 259 32 209109214 209109217 by decide +kernel)
  have z1 := log_bounds (show logTest 9 32 (-126851134) (-126851131) by decide +kernel)
  have z2 := log_bounds (show logTest 3 32 (-236712363) (-236712360) by decide +kernel)
  have z3 := log_bounds (show logTest 572457293 2766190000 (-157528810) (-157528803) by decide +kernel)
  have z4 := log_bounds (show logTest 1297 2500 (-65623684) (-65623681) by decide +kernel)
  have z5 := log_bounds (show logTest 1297 5000 (-134938402) (-134938399) by decide +kernel)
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

theorem arch : ArchBound 1234 3740 5026 126 34981 1981 (-939830) := by
  have hA : Budget plan (-939830) := by norm_num [Budget,LinePlan.μ,plan]
  exact @arch_of_valid plan _ valid hA (by decide) (by decide) (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Real0162x55

namespace Erdos699.Peaks.Eight.Ord0162
open Nine FourPoint Hk Hk.Next25 Erdos699.Peaks.Eight.Hk.Next25.Real0162x55
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

theorem price55 {n : ℕ} {w : Quad}
    (hrank : PairRank 1234 3740 5026 0 126 1981 30152)
    (hin : JointSlots.Input n w) :
    207800000000 ≤ price25 6260 4974 126 34981 (levels n).a (levels n).c := by
  have hp := price_lower25 (x:=1234) (y:=3740) (z:=5026) (k:=126) (r:=1981) (H:=34981)
    (n:=n) (w:=w) (A:=(-939830)) (B:=30152) (C:=20780) (G:=949202) hrank (@arch)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) hin
  norm_num at hp
  exact hp

end Erdos699.Peaks.Eight.Ord0162
