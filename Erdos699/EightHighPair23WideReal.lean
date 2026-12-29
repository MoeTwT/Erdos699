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
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded.HighPair23WideReal
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![4443/2500, 85361/10000, 19/2]
def r : Fin 3 → ℝ := ![4443/2500, 4639/10000, 1/2]
def s : Fin 3 → ℝ := ![15557/2500, 5361/10000, 1/2]
def ρ : Fin 3 → ℝ := ![1304940823/24097500, 651490371/772280000, 186100173/168972500]
def A : Fin 3 → ℕ := ![1337, 2976, 1529]
def W : Fin 4 → ℕ := ![2206, 0, 4107, 3687]
def f : Fin 3 → ℝ := ![59491/100000, 40509/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,545,16420,46431,47408,37⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) Arch.pole W (A i) 545 := by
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

def commonSlope : ℝ := -630122/10000000
def offset : Fin 3 → ℝ := ![4820371/1000000000, 598751/500000000, 0]

private theorem line0 : pairIntercept plan f 0 ≤ offset 0 ∧ pairSlope plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 4443 2500 57503907 57503911 by decide +kernel)
  have z1 := log_bounds (show logTest 15557 2500 182821995 182821999 by decide +kernel)
  have z2 := log_bounds (show logTest 18057 2500 197724267 197724271 by decide +kernel)
  have z3 := log_bounds (show logTest 1304940823 24097500 399180484 399180491 by decide +kernel)
  have z4 := log_bounds (show logTest 6484519 200000000 (-342889975) (-342889969) by decide +kernel)
  have z5 := log_bounds (show logTest 46995481 200000000 (-144826595) (-144826588) by decide +kernel)
  have z6 := log_bounds (show logTest 20255481 100000000 (-159674479) (-159674473) by decide +kernel)
  have z7 := log_bounds (show logTest 1337 10000 (-201215681) (-201215677) by decide +kernel)
  have z8 := log_bounds (show logTest 20255481 200000000 (-228989198) (-228989191) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : pairIntercept plan f 1 ≤ offset 1 ∧ pairSlope plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 85361 10000 214430421 214430425 by decide +kernel)
  have z1 := log_bounds (show logTest 5361 10000 (-62343459) (-62343455) by decide +kernel)
  have z2 := log_bounds (show logTest 4639 10000 (-76808629) (-76808625) by decide +kernel)
  have z3 := log_bounds (show logTest 651490371 772280000 (-17008460) (-17008452) by decide +kernel)
  have z4 := log_bounds (show logTest 4415481 200000000 (-381320062) (-381320056) by decide +kernel)
  have z5 := log_bounds (show logTest 114624519 200000000 (-55665567) (-55665560) by decide +kernel)
  have z6 := log_bounds (show logTest 55104519 100000000 (-59593849) (-59593842) by decide +kernel)
  have z7 := log_bounds (show logTest 186 625 (-121200499) (-121200496) by decide +kernel)
  have z8 := log_bounds (show logTest 55104519 200000000 (-128908567) (-128908560) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : pairIntercept plan f 2 ≤ offset 2 ∧ pairSlope plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 19 2 225129179 225129181 by decide +kernel)
  have z1 := log_bounds (show logTest 3 2 40546510 40546512 by decide +kernel)
  have z2 := log_bounds (show logTest 1 2 (-69314719) (-69314717) by decide +kernel)
  have z3 := log_bounds (show logTest 186100173 168972500 9654908 9654915 by decide +kernel)
  have z4 := log_bounds (show logTest 1529 5000 (-118482400) (-118482396) by decide +kernel)
  have z5 := log_bounds (show logTest 1529 10000 (-187797118) (-187797114) by decide +kernel)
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

theorem arch : Pair.ArchBound 2206 0 4107 3687 545 16420 46431 47445 q r := by
  exact @pairArch plan valid 46431 (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Rounded.HighPair23WideReal
