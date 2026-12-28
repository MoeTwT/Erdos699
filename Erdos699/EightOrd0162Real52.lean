module

public import Erdos699.EightNext25PairReal
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-line estimate for placement 0162, parameter 52

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x52
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![18521/10000, 43103/5000, 19/2]
def r : Fin 3 → ℝ := ![18521/10000, 1897/5000, 1/2]
def s : Fin 3 → ℝ := ![61479/10000, 3103/5000, 1/2]
def ρ : Fin 3 → ℝ := ![1035296223/17588000, 59522189/76479000, 336278163/338425000]
def A : Fin 3 → ℕ := ![1437, 2238, 1392]
def W : Fin 4 → ℕ := ![2315, 0, 4693, 2992]
def f : Fin 3 → ℝ := ![35011/50000, 14989/50000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,367,16345,4240,34743,388⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) Arch.pole W (A i) 367 := by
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

def commonSlope : ℝ := -611932/10000000
def offset : Fin 3 → ℝ := ![3182373/1000000000, 4231/12500000, 0]

private theorem line0 : pairIntercept plan f 0 ≤ offset 0 ∧ pairSlope plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 18521 10000 61632011 61632015 by decide +kernel)
  have z1 := log_bounds (show logTest 61479 10000 181611054 181611058 by decide +kernel)
  have z2 := log_bounds (show logTest 71479 10000 196681859 196681863 by decide +kernel)
  have z3 := log_bounds (show logTest 1035296223 17588000 407522598 407522605 by decide +kernel)
  have z4 := log_bounds (show logTest 12849037 500000000 (-366133926) (-366133920) by decide +kernel)
  have z5 := log_bounds (show logTest 130850963 500000000 (-134054915) (-134054908) by decide +kernel)
  have z6 := log_bounds (show logTest 59000963 250000000 (-144390719) (-144390712) by decide +kernel)
  have z7 := log_bounds (show logTest 1437 10000 (-194002750) (-194002746) by decide +kernel)
  have z8 := log_bounds (show logTest 59000963 500000000 (-213705437) (-213705430) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : pairIntercept plan f 1 ≤ offset 1 ∧ pairSlope plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 43103 5000 215415467 215415471 by decide +kernel)
  have z1 := log_bounds (show logTest 3103 5000 (-47706855) (-47706851) by decide +kernel)
  have z2 := log_bounds (show logTest 1897 5000 (-96916424) (-96916420) by decide +kernel)
  have z3 := log_bounds (show logTest 59522189 76479000 (-25066706) (-25066699) by decide +kernel)
  have z4 := log_bounds (show logTest 5500963 500000000 (-450968496) (-450968490) by decide +kernel)
  have z5 := log_bounds (show logTest 218299037 500000000 (-82874228) (-82874221) by decide +kernel)
  have z6 := log_bounds (show logTest 106399037 250000000 (-85426443) (-85426436) by decide +kernel)
  have z7 := log_bounds (show logTest 1119 5000 (-149700250) (-149700246) by decide +kernel)
  have z8 := log_bounds (show logTest 106399037 500000000 (-154741161) (-154741154) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : pairIntercept plan f 2 ≤ offset 2 ∧ pairSlope plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 19 2 225129179 225129181 by decide +kernel)
  have z1 := log_bounds (show logTest 3 2 40546510 40546512 by decide +kernel)
  have z2 := log_bounds (show logTest 1 2 (-69314719) (-69314717) by decide +kernel)
  have z3 := log_bounds (show logTest 336278163 338425000 (-636385) (-636378) by decide +kernel)
  have z4 := log_bounds (show logTest 174 625 (-127869637) (-127869633) by decide +kernel)
  have z5 := log_bounds (show logTest 87 625 (-197184355) (-197184351) by decide +kernel)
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

theorem arch : Pair.ArchBound 2315 0 4693 2992 367 16345 4240 35131 q r := by
  exact @pairArch plan valid 4240 (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x52

namespace Erdos699.Peaks.Eight.Ord0162
open Nine FourPoint Hk Hk.Next25 Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x52
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

theorem price52 {n : ℕ} {w : Quad}
    (hrank : PairRank 2315 0 4693 2992 367 4240 74848)
    (hin : JointSlots.Input n w) :
    396830000000 ≤ pairPrice 7008 5307 0 367 16345 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),2,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (t:=2) (C₀:=39683) (A:=35131) (B:=74848)
    (m₀:=2315) (m₁:=0) (m₂:=4693) (m₃:=2992) (k:=367) (h:=16345) (r:=4240)
    (q:=q) (ρ:=r) hrank arch (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    valid.rPos hne hside hin
  norm_num at hp
  exact hp

end Erdos699.Peaks.Eight.Ord0162
