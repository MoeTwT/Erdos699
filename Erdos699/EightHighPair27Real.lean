module

public import Erdos699.EightNext25PairReal
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified three-line estimate for the larger row height

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded.HighPair27Real
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![7479/5000, 37487/5000, 17/2]
def r : Fin 3 → ℝ := ![7479/5000, 2487/5000, 1/2]
def s : Fin 3 → ℝ := ![27521/5000, 2487/5000, 1/2]
def ρ : Fin 3 → ℝ := ![131363771/3133125, 18803763/21888125, 175560273/150040000]
def A : Fin 3 → ℕ := ![1251, 3655, 1964]
def W : Fin 4 → ℕ := ![2042, 3896, 4062, 0]
def f : Fin 3 → ℝ := ![53481/100000, 46519/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,286,16140,47236,112464,36⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) Arch.pole W (A i) 286 := by
  fin_cases i
  · refine ⟨1,?_,by decide,?_⟩
    · norm_num [s,q,Arch.pole]
    · norm_num [q,r,Arch.pole,W,A,Fin.sum_univ_four]
  · refine ⟨1,?_,by decide,?_⟩
    · norm_num [s,q,Arch.pole]
    · norm_num [q,r,Arch.pole,W,A,Fin.sum_univ_four]
  · refine ⟨2,?_,by decide,?_⟩
    · norm_num [s,q,Arch.pole]
    · norm_num [q,r,Arch.pole,W,A,Fin.sum_univ_four]

def commonSlope : ℝ := 550361/10000000
def offset : Fin 3 → ℝ := ![575059/500000000, 49231/100000000, 0]

private theorem line0 : pairIntercept plan f 0 ≤ offset 0 ∧ pairSlope plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 7479 5000 40266116 40266120 by decide +kernel)
  have z1 := log_bounds (show logTest 27521 5000 170551142 170551146 by decide +kernel)
  have z2 := log_bounds (show logTest 32521 5000 187244810 187244814 by decide +kernel)
  have z3 := log_bounds (show logTest 131363771 3133125 373593941 373593947 by decide +kernel)
  have z4 := log_bounds (show logTest 7647783 500000000 (-418019233) (-418019226) by decide +kernel)
  have z5 := log_bounds (show logTest 117452217 500000000 (-144857655) (-144857647) by decide +kernel)
  have z6 := log_bounds (show logTest 54902217 250000000 (-151590722) (-151590715) by decide +kernel)
  have z7 := log_bounds (show logTest 1251 10000 (-207864188) (-207864184) by decide +kernel)
  have z8 := log_bounds (show logTest 54902217 500000000 (-220905440) (-220905433) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : pairIntercept plan f 1 ≤ offset 1 ∧ pairSlope plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 37487 5000 201455627 201455632 by decide +kernel)
  have z1 := log_bounds (show logTest 2487 5000 (-69836077) (-69836073) by decide +kernel)
  have z2 := log_bounds (show logTest 2513 5000 (-68796067) (-68796063) by decide +kernel)
  have z3 := log_bounds (show logTest 18803763 21888125 (-15188727) (-15188721) by decide +kernel)
  have z4 := log_bounds (show logTest 6652217 500000000 (-431965795) (-431965788) by decide +kernel)
  have z5 := log_bounds (show logTest 358847783 500000000 (-33170984) (-33170977) by decide +kernel)
  have z6 := log_bounds (show logTest 176097783 250000000 (-35042153) (-35042146) by decide +kernel)
  have z7 := log_bounds (show logTest 731 2000 (-100648902) (-100648898) by decide +kernel)
  have z8 := log_bounds (show logTest 176097783 500000000 (-104356871) (-104356864) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : pairIntercept plan f 2 ≤ offset 2 ∧ pairSlope plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 17 2 214006615 214006617 by decide +kernel)
  have z1 := log_bounds (show logTest 3 2 40546510 40546512 by decide +kernel)
  have z2 := log_bounds (show logTest 1 2 (-69314719) (-69314717) by decide +kernel)
  have z3 := log_bounds (show logTest 175560273 150040000 15708046 15708053 by decide +kernel)
  have z4 := log_bounds (show logTest 491 1250 (-93445472) (-93445469) by decide +kernel)
  have z5 := log_bounds (show logTest 491 2500 (-162760190) (-162760187) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5]

private theorem lines (i : Fin 3) : pairIntercept plan f i ≤ offset i ∧ pairSlope plan f i ≤ commonSlope := by
  fin_cases i
  · exact line0
  · exact line1
  · exact line2

private theorem shape (i : Fin 3) :
    0 < r i ∧ 0 < ρ i ∧ plan.μ < plan.α i ∧
      r i ^ 2 * plan.μ * (2 * plan.α i - plan.μ) ≤ ρ i ^ 2 * 4 * (plan.α i - plan.μ) ^ 2 ∧
      plan.μ * f i ∈ Set.Icc 0 plan.μ := by
  fin_cases i <;> norm_num [r,ρ,LinePlan.α,LinePlan.μ,A,f,plan,Set.mem_Icc]

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,decay,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,pairSupport plan f offset commonSlope shape lines ?_⟩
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
    fin_cases i <;> fin_cases j <;> norm_num [r,q,Arch.pole,plan]
  · norm_num [Fin.sum_univ_three,offset,commonSlope,LinePlan.μ,plan]

theorem arch : Pair.ArchBound 2042 3896 4062 0 286 16140 47236 112500 q r := by
  exact @pairArch plan valid 47236 (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Rounded.HighPair27Real
