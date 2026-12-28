module

public import Erdos699.EightNext25Cut
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-line estimate for placement 0162, parameter 48

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Real0162x48
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![1937/2000, 1263811/160000, 259/32]
def r : Fin 3 → ℝ := ![1937/2000, 13811/160000, 3/32]
def s : Fin 3 → ℝ := ![1711/250, 13811/160000, 3/32]
def ρ : Fin 3 → ℝ := ![31603362351/124756000, 34583953839/182406400000, 888917689/4435404000]
def A : Fin 3 → ℕ := ![694, 3619, 2472]
def W : Fin 4 → ℕ := ![1224, 4033, 4743, 0]
def f : Fin 3 → ℝ := ![64933/100000, 35067/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,123,35157,1971,1810628,1788⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) pole25 W (A i) 123 := by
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

def commonSlope : ℝ := 17679369/10000000
def offset : Fin 3 → ℝ := ![229117/500000000, 33429/500000000, 0]

private theorem line0 : intercept plan f 0 ≤ offset 0 ∧ slopeAt plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 1937 2000 (-3200681) (-3200678) by decide +kernel)
  have z1 := log_bounds (show logTest 1711 250 192337234 192337237 by decide +kernel)
  have z2 := log_bounds (show logTest 14063 2000 195040004 195040008 by decide +kernel)
  have z3 := log_bounds (show logTest 31603362351 124756000 553465893 553465901 by decide +kernel)
  have z4 := log_bounds (show logTest 7986759 1000000000 (-482997027) (-482997020) by decide +kernel)
  have z5 := log_bounds (show logTest 130813241 1000000000 (-203398465) (-203398458) by decide +kernel)
  have z6 := log_bounds (show logTest 61413241 500000000 (-209698267) (-209698260) by decide +kernel)
  have z7 := log_bounds (show logTest 347 5000 (-266786843) (-266786839) by decide +kernel)
  have z8 := log_bounds (show logTest 61413241 1000000000 (-279012985) (-279012978) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : intercept plan f 1 ≤ offset 1 ∧ slopeAt plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 1263811 160000 206671320 206671325 by decide +kernel)
  have z1 := log_bounds (show logTest 13811 160000 (-244970846) (-244970842) by decide +kernel)
  have z2 := log_bounds (show logTest 16189 160000 (-229084184) (-229084179) by decide +kernel)
  have z3 := log_bounds (show logTest 34583953839 182406400000 (-166284739) (-166284731) by decide +kernel)
  have z4 := log_bounds (show logTest 4313241 1000000000 (-544606572) (-544606565) by decide +kernel)
  have z5 := log_bounds (show logTest 719486759 1000000000 (-32921719) (-32921712) by decide +kernel)
  have z6 := log_bounds (show logTest 357586759 500000000 (-33523012) (-33523005) by decide +kernel)
  have z7 := log_bounds (show logTest 3619 10000 (-101638737) (-101638733) by decide +kernel)
  have z8 := log_bounds (show logTest 357586759 1000000000 (-102837730) (-102837723) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,pole25,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : intercept plan f 2 ≤ offset 2 ∧ slopeAt plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 259 32 209109214 209109217 by decide +kernel)
  have z1 := log_bounds (show logTest 9 32 (-126851134) (-126851131) by decide +kernel)
  have z2 := log_bounds (show logTest 3 32 (-236712363) (-236712360) by decide +kernel)
  have z3 := log_bounds (show logTest 888917689 4435404000 (-160736938) (-160736930) by decide +kernel)
  have z4 := log_bounds (show logTest 309 625 (-70441039) (-70441036) by decide +kernel)
  have z5 := log_bounds (show logTest 309 1250 (-139755757) (-139755754) by decide +kernel)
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

theorem arch : ArchBound 1224 4033 4743 123 35157 1971 (-926069) := by
  have hA : Budget plan (-926069) := by norm_num [Budget,LinePlan.μ,plan]
  exact @arch_of_valid plan _ valid hA (by decide) (by decide) (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Real0162x48

namespace Erdos699.Peaks.Eight.Ord0162
open Nine FourPoint Hk Hk.Next25 Erdos699.Peaks.Eight.Hk.Next25.Real0162x48
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

theorem price48 {n : ℕ} {w : Quad}
    (hrank : PairRank 1224 4033 4743 0 123 1971 56772)
    (hin : JointSlots.Input n w) :
    322110000000 ≤ price25 5967 5257 123 35157 (levels n).a (levels n).c := by
  have hp := price_lower25 (x:=1224) (y:=4033) (z:=4743) (k:=123) (r:=1971) (H:=35157)
    (n:=n) (w:=w) (A:=(-926069)) (B:=56772) (C:=32211) (G:=950630) hrank (@arch)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) hin
  norm_num at hp
  exact hp

end Erdos699.Peaks.Eight.Ord0162
