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
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded.HighPair23Real
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![16737/10000, 42587/5000, 19/2]
def r : Fin 3 → ℝ := ![16737/10000, 2413/5000, 1/2]
def s : Fin 3 → ℝ := ![63263/10000, 2587/5000, 1/2]
def ρ : Fin 3 → ℝ := ![5356084931/98260000, 336230981/391315000, 384506119/342185000]
def A : Fin 3 → ℕ := ![1244, 3469, 1890]
def W : Fin 4 → ℕ := ![2042, 0, 4062, 3896]
def f : Fin 3 → ℝ := ![60867/100000, 39133/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,286,17388,43845,105180,41⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) Arch.pole W (A i) 286 := by
  fin_cases i
  · refine ⟨2,?_,by decide,?_⟩
    · norm_num [s,q,Arch.pole]
    · norm_num [q,r,Arch.pole,W,A,Fin.sum_univ_four]
  · refine ⟨2,?_,by decide,?_⟩
    · norm_num [s,q,Arch.pole]
    · norm_num [q,r,Arch.pole,W,A,Fin.sum_univ_four]
  · refine ⟨3,?_,by decide,?_⟩
    · norm_num [s,q,Arch.pole]
    · norm_num [q,r,Arch.pole,W,A,Fin.sum_univ_four]

def commonSlope : ℝ := 397335/10000000
def offset : Fin 3 → ℝ := ![60469/40000000, 45003/125000000, 0]

private theorem line0 : pairIntercept plan f 0 ≤ offset 0 ∧ pairSlope plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 16737 10000 51503672 51503677 by decide +kernel)
  have z1 := log_bounds (show logTest 63263 10000 184471553 184471557 by decide +kernel)
  have z2 := log_bounds (show logTest 73263 10000 199147059 199147064 by decide +kernel)
  have z3 := log_bounds (show logTest 5356084931 98260000 399837150 399837157 by decide +kernel)
  have z4 := log_bounds (show logTest 8703981 500000000 (-405082762) (-405082756) by decide +kernel)
  have z5 := log_bounds (show logTest 115696019 500000000 (-146364191) (-146364184) by decide +kernel)
  have z6 := log_bounds (show logTest 53496019 250000000 (-154185371) (-154185364) by decide +kernel)
  have z7 := log_bounds (show logTest 311 2500 (-208425312) (-208425308) by decide +kernel)
  have z8 := log_bounds (show logTest 53496019 500000000 (-223500089) (-223500082) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : pairIntercept plan f 1 ≤ offset 1 ∧ pairSlope plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 42587 5000 214211111 214211115 by decide +kernel)
  have z1 := log_bounds (show logTest 2587 5000 (-65893903) (-65893899) by decide +kernel)
  have z2 := log_bounds (show logTest 2413 5000 (-72856715) (-72856711) by decide +kernel)
  have z3 := log_bounds (show logTest 336230981 391315000 (-15171453) (-15171446) by decide +kernel)
  have z4 := log_bounds (show logTest 5596019 500000000 (-449255268) (-449255261) by decide +kernel)
  have z5 := log_bounds (show logTest 341303981 500000000 (-38183461) (-38183454) by decide +kernel)
  have z6 := log_bounds (show logTest 167853981 250000000 (-39836651) (-39836644) by decide +kernel)
  have z7 := log_bounds (show logTest 3469 10000 (-105871874) (-105871870) by decide +kernel)
  have z8 := log_bounds (show logTest 167853981 500000000 (-109151369) (-109151362) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : pairIntercept plan f 2 ≤ offset 2 ∧ pairSlope plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 19 2 225129179 225129181 by decide +kernel)
  have z1 := log_bounds (show logTest 3 2 40546510 40546512 by decide +kernel)
  have z2 := log_bounds (show logTest 1 2 (-69314719) (-69314717) by decide +kernel)
  have z3 := log_bounds (show logTest 384506119 342185000 11660814 11660821 by decide +kernel)
  have z4 := log_bounds (show logTest 189 500 (-97286110) (-97286107) by decide +kernel)
  have z5 := log_bounds (show logTest 189 1000 (-166600828) (-166600825) by decide +kernel)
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

theorem arch : Pair.ArchBound 2042 0 4062 3896 286 17388 43845 105221 q r := by
  exact @pairArch plan valid 43845 (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Rounded.HighPair23Real
