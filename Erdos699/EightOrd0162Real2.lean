module

public import Erdos699.EightNext25PairReal
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-line estimate for placement 0162, parameter 2

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x2
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![17439/10000, 16977/2000, 19/2]
def r : Fin 3 → ℝ := ![17439/10000, 977/2000, 1/2]
def s : Fin 3 → ℝ := ![62561/10000, 977/2000, 1/2]
def ρ : Fin 3 → ℝ := ![2615589603/50575000, 68221629/77561000, 156905903/134892000]
def A : Fin 3 → ℕ := ![1288, 3361, 1852]
def W : Fin 4 → ℕ := ![2108, 0, 3798, 4094]
def f : Fin 3 → ℝ := ![13369/25000, 11631/25000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,408,16669,4158,60984,404⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) Arch.pole W (A i) 408 := by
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

def commonSlope : ℝ := -177114/10000000
def offset : Fin 3 → ℝ := ![28457/12500000, 934189/1000000000, 0]

private theorem line0 : pairIntercept plan f 0 ≤ offset 0 ∧ pairSlope plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 17439 10000 55612396 55612401 by decide +kernel)
  have z1 := log_bounds (show logTest 62561 10000 183355697 183355701 by decide +kernel)
  have z2 := log_bounds (show logTest 72561 10000 198184247 198184252 by decide +kernel)
  have z3 := log_bounds (show logTest 2615589603 50575000 394578740 394578747 by decide +kernel)
  have z4 := log_bounds (show logTest 681819 31250000 (-382501046) (-382501040) by decide +kernel)
  have z5 := log_bounds (show logTest 7368181 31250000 (-144484854) (-144484848) by decide +kernel)
  have z6 := log_bounds (show logTest 3343181 15625000 (-154194948) (-154194942) by decide +kernel)
  have z7 := log_bounds (show logTest 161 1250 (-204949448) (-204949445) by decide +kernel)
  have z8 := log_bounds (show logTest 3343181 31250000 (-223509666) (-223509660) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : pairIntercept plan f 1 ≤ offset 1 ∧ pairSlope plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 16977 2000 213871229 213871233 by decide +kernel)
  have z1 := log_bounds (show logTest 977 2000 (-71641582) (-71641579) by decide +kernel)
  have z2 := log_bounds (show logTest 1023 2000 (-67040771) (-67040767) by decide +kernel)
  have z3 := log_bounds (show logTest 68221629 77561000 (-12830310) (-12830303) by decide +kernel)
  have z4 := log_bounds (show logTest 593181 31250000 (-396427510) (-396427504) by decide +kernel)
  have z5 := log_bounds (show logTest 20413069 31250000 (-42584408) (-42584401) by decide +kernel)
  have z6 := log_bounds (show logTest 1238743 1953125 (-45533353) (-45533347) by decide +kernel)
  have z7 := log_bounds (show logTest 3361 10000 (-109034656) (-109034652) by decide +kernel)
  have z8 := log_bounds (show logTest 1238743 3906250 (-114848071) (-114848065) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : pairIntercept plan f 2 ≤ offset 2 ∧ pairSlope plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 19 2 225129179 225129181 by decide +kernel)
  have z1 := log_bounds (show logTest 3 2 40546510 40546512 by decide +kernel)
  have z2 := log_bounds (show logTest 1 2 (-69314719) (-69314717) by decide +kernel)
  have z3 := log_bounds (show logTest 156905903 134892000 15117179 15117186 by decide +kernel)
  have z4 := log_bounds (show logTest 463 1250 (-99317179) (-99317176) by decide +kernel)
  have z5 := log_bounds (show logTest 463 2500 (-168631897) (-168631894) by decide +kernel)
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

theorem arch : Pair.ArchBound 2108 0 3798 4094 408 16669 4158 61388 q r := by
  exact @pairArch plan valid 4158 (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x2

namespace Erdos699.Peaks.Eight.Ord0162
open Nine FourPoint Hk Hk.Next25 Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x2
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

theorem price2 {n : ℕ} {w : Quad}
    (hrank : PairRank 2108 0 3798 4094 408 4158 118280)
    (hin : JointSlots.Input n w) :
    568640000000 ≤ pairPrice 5906 6202 0 408 16669 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),2,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (t:=2) (C₀:=56864) (A:=61388) (B:=118280)
    (m₀:=2108) (m₁:=0) (m₂:=3798) (m₃:=4094) (k:=408) (h:=16669) (r:=4158)
    (q:=q) (ρ:=r) hrank arch (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    valid.rPos hne hside hin
  norm_num at hp
  exact hp

end Erdos699.Peaks.Eight.Ord0162
