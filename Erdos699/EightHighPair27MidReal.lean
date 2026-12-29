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
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded.HighPair27MidReal
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![7437/5000, 15037/2000, 17/2]
def r : Fin 3 → ℝ := ![7437/5000, 963/2000, 1/2]
def s : Fin 3 → ℝ := ![27563/5000, 1037/2000, 1/2]
def ρ : Fin 3 → ℝ := ![2114684593/49075000, 118390493/140252000, 68828669/60311000]
def A : Fin 3 → ℕ := ![1249, 3457, 1891]
def W : Fin 4 → ℕ := ![2042, 4062, 3896, 0]
def f : Fin 3 → ℝ := ![55261/100000, 44739/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,286,16180,47119,115905,36⟩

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

def commonSlope : ℝ := 568945/10000000
def offset : Fin 3 → ℝ := ![615653/500000000, 228191/500000000, 0]

private theorem line0 : pairIntercept plan f 0 ≤ offset 0 ∧ pairSlope plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 7437 5000 39702961 39702965 by decide +kernel)
  have z1 := log_bounds (show logTest 27563 5000 170703636 170703640 by decide +kernel)
  have z2 := log_bounds (show logTest 32563 5000 187373874 187373878 by decide +kernel)
  have z3 := log_bounds (show logTest 2114684593 49075000 376331118 376331125 by decide +kernel)
  have z4 := log_bounds (show logTest 7902323 500000000 (-414745137) (-414745130) by decide +kernel)
  have z5 := log_bounds (show logTest 116997677 500000000 (-145245405) (-145245398) by decide +kernel)
  have z6 := log_bounds (show logTest 54547677 250000000 (-152238582) (-152238576) by decide +kernel)
  have z7 := log_bounds (show logTest 1249 10000 (-208024188) (-208024184) by decide +kernel)
  have z8 := log_bounds (show logTest 54547677 500000000 (-221553301) (-221553294) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : pairIntercept plan f 1 ≤ offset 1 ∧ pairSlope plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 15037 2000 201736663 201736667 by decide +kernel)
  have z1 := log_bounds (show logTest 1037 2000 (-65681527) (-65681523) by decide +kernel)
  have z2 := log_bounds (show logTest 963 2000 (-73084907) (-73084903) by decide +kernel)
  have z3 := log_bounds (show logTest 118390493 140252000 (-16945241) (-16945235) by decide +kernel)
  have z4 := log_bounds (show logTest 6397677 500000000 (-435867317) (-435867311) by decide +kernel)
  have z5 := log_bounds (show logTest 339302323 500000000 (-38771662) (-38771654) by decide +kernel)
  have z6 := log_bounds (show logTest 166452323 250000000 (-40675203) (-40675196) by decide +kernel)
  have z7 := log_bounds (show logTest 3457 10000 (-106218395) (-106218391) by decide +kernel)
  have z8 := log_bounds (show logTest 166452323 500000000 (-109989921) (-109989914) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : pairIntercept plan f 2 ≤ offset 2 ∧ pairSlope plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 17 2 214006615 214006617 by decide +kernel)
  have z1 := log_bounds (show logTest 3 2 40546510 40546512 by decide +kernel)
  have z2 := log_bounds (show logTest 1 2 (-69314719) (-69314717) by decide +kernel)
  have z3 := log_bounds (show logTest 68828669 60311000 13210582 13210588 by decide +kernel)
  have z4 := log_bounds (show logTest 1891 5000 (-97233214) (-97233210) by decide +kernel)
  have z5 := log_bounds (show logTest 1891 10000 (-166547932) (-166547928) by decide +kernel)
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

theorem arch : Pair.ArchBound 2042 4062 3896 0 286 16180 47119 115941 q r := by
  exact @pairArch plan valid 47119 (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Rounded.HighPair27MidReal
