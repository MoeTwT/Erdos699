module

public import Erdos699.EightNext25PairReal
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-line estimate for placement 0162, parameter 42

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x42
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![16907/10000, 21241/2500, 19/2]
def r : Fin 3 → ℝ := ![16907/10000, 1241/2500, 1/2]
def s : Fin 3 → ℝ := ![63093/10000, 1241/2500, 1/2]
def ρ : Fin 3 → ℝ := ![5314775301/100360000, 170755013/195232500, 195935337/170142500]
def A : Fin 3 → ℕ := ![1249, 3638, 1964]
def W : Fin 4 → ℕ := ![2042, 0, 3896, 4062]
def f : Fin 3 → ℝ := ![55961/100000, 44039/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,286,17211,4027,93606,430⟩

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

def commonSlope : ℝ := 331384/10000000
def offset : Fin 3 → ℝ := ![25617/20000000, 89701/200000000, 0]

private theorem line0 : pairIntercept plan f 0 ≤ offset 0 ∧ pairSlope plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 16907 10000 52514262 52514267 by decide +kernel)
  have z1 := log_bounds (show logTest 63093 10000 184202471 184202476 by decide +kernel)
  have z2 := log_bounds (show logTest 73093 10000 198914749 198914753 by decide +kernel)
  have z3 := log_bounds (show logTest 5314775301 100360000 396948226 396948233 by decide +kernel)
  have z4 := log_bounds (show logTest 8002423 500000000 (-413486376) (-413486369) by decide +kernel)
  have z5 := log_bounds (show logTest 116897577 500000000 (-145330999) (-145330992) by decide +kernel)
  have z6 := log_bounds (show logTest 54447577 250000000 (-152422260) (-152422253) by decide +kernel)
  have z7 := log_bounds (show logTest 1249 10000 (-208024188) (-208024184) by decide +kernel)
  have z8 := log_bounds (show logTest 54447577 500000000 (-221736978) (-221736971) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : pairIntercept plan f 1 ≤ offset 1 ∧ pairSlope plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 21241 2500 213964253 213964257 by decide +kernel)
  have z1 := log_bounds (show logTest 1241 2500 (-70037324) (-70037321) by decide +kernel)
  have z2 := log_bounds (show logTest 1259 2500 (-68597299) (-68597296) by decide +kernel)
  have z3 := log_bounds (show logTest 170755013 195232500 (-13396133) (-13396126) by decide +kernel)
  have z4 := log_bounds (show logTest 6297577 500000000 (-437444318) (-437444311) by decide +kernel)
  have z5 := log_bounds (show logTest 357502423 500000000 (-33546600) (-33546592) by decide +kernel)
  have z6 := log_bounds (show logTest 175602423 250000000 (-35323847) (-35323840) by decide +kernel)
  have z7 := log_bounds (show logTest 1819 5000 (-101115103) (-101115099) by decide +kernel)
  have z8 := log_bounds (show logTest 175602423 500000000 (-104638565) (-104638558) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : pairIntercept plan f 2 ≤ offset 2 ∧ pairSlope plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 19 2 225129179 225129181 by decide +kernel)
  have z1 := log_bounds (show logTest 3 2 40546510 40546512 by decide +kernel)
  have z2 := log_bounds (show logTest 1 2 (-69314719) (-69314717) by decide +kernel)
  have z3 := log_bounds (show logTest 195935337 170142500 14114833 14114841 by decide +kernel)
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

theorem arch : Pair.ArchBound 2042 0 3896 4062 286 17211 4027 94036 q r := by
  exact @pairArch plan valid 4027 (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x42

namespace Erdos699.Peaks.Eight.Ord0162
open Nine FourPoint Hk Hk.Next25 Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x42
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

theorem price42 {n : ℕ} {w : Quad}
    (hrank : PairRank 2042 0 3896 4062 286 4027 136845)
    (hin : JointSlots.Input n w) :
    427960000000 ≤ pairPrice 5938 6104 0 286 17211 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),2,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (t:=2) (C₀:=42796) (A:=94036) (B:=136845)
    (m₀:=2042) (m₁:=0) (m₂:=3896) (m₃:=4062) (k:=286) (h:=17211) (r:=4027)
    (q:=q) (ρ:=r) hrank arch (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    valid.rPos hne hside hin
  norm_num at hp
  exact hp

end Erdos699.Peaks.Eight.Ord0162
