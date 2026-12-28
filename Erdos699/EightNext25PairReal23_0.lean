module

public import Erdos699.EightNext25PairReal
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified three-line estimate for row 23_0

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded.Row23_0
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![369/200, 8613/1000, 19/2]
def r : Fin 3 → ℝ := ![369/200, 387/1000, 1/2]
def s : Fin 3 → ℝ := ![1231/200, 613/1000, 1/2]
def ρ : Fin 3 → ℝ := ![1295226/22175, 750402/956875, 1357997/1353600]
def A : Fin 3 → ℕ := ![1427, 2318, 1443]
def W : Fin 4 → ℕ := ![2296, 0, 4648, 3056]
def f : Fin 3 → ℝ := ![69006/100000, 30994/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,346,16397,3900,38252,423⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) Arch.pole W (A i) 346 := by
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

def commonSlope : ℝ := -511019/10000000
def offset : Fin 3 → ℝ := ![2767721/1000000000, 323875/1000000000, 0]

private theorem line0 : pairIntercept plan f 0 ≤ offset 0 ∧ pairSlope plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 369 200 61247926 61247929 by decide +kernel)
  have z1 := log_bounds (show logTest 1031 200 163996710 163996714 by decide +kernel)
  have z2 := log_bounds (show logTest 1231 200 181726474 181726478 by decide +kernel)
  have z3 := log_bounds (show logTest 1431 200 196781140 196781143 by decide +kernel)
  have z4 := log_bounds (show logTest 1295226 22175 406747492 406747497 by decide +kernel)
  have z5 := log_bounds (show logTest 5969019 250000000 (-373487836) (-373487829) by decide +kernel)
  have z6 := log_bounds (show logTest 65380981 250000000 (-134122955) (-134122948) by decide +kernel)
  have z7 := log_bounds (show logTest 29705981 125000000 (-143696536) (-143696530) by decide +kernel)
  have z8 := log_bounds (show logTest 1427 10000 (-194701077) (-194701073) by decide +kernel)
  have z9 := log_bounds (show logTest 29705981 250000000 (-213011255) (-213011248) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line1 : pairIntercept plan f 1 ≤ offset 1 ∧ pairSlope plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 8613 1000 215327267 215327271 by decide +kernel)
  have z1 := log_bounds (show logTest 1613 1000 47809578 47809582 by decide +kernel)
  have z2 := log_bounds (show logTest 613 1000 (-48939036) (-48939032) by decide +kernel)
  have z3 := log_bounds (show logTest 387 1000 (-94933060) (-94933057) by decide +kernel)
  have z4 := log_bounds (show logTest 750402 956875 (-24306373) (-24306368) by decide +kernel)
  have z5 := log_bounds (show logTest 2680981 250000000 (-453527818) (-453527811) by decide +kernel)
  have z6 := log_bounds (show logTest 113219019 250000000 (-79213679) (-79213672) by decide +kernel)
  have z7 := log_bounds (show logTest 55269019 125000000 (-81610126) (-81610119) by decide +kernel)
  have z8 := log_bounds (show logTest 1159 5000 (-146188037) (-146188033) by decide +kernel)
  have z9 := log_bounds (show logTest 55269019 250000000 (-150924844) (-150924837) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line2 : pairIntercept plan f 2 ≤ offset 2 ∧ pairSlope plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 19 2 225129179 225129181 by decide +kernel)
  have z1 := log_bounds (show logTest 5 2 91629072 91629074 by decide +kernel)
  have z2 := log_bounds (show logTest 3 2 40546510 40546512 by decide +kernel)
  have z3 := log_bounds (show logTest 1 2 (-69314719) (-69314717) by decide +kernel)
  have z4 := log_bounds (show logTest 1357997 1353600 324308 324314 by decide +kernel)
  have z5 := log_bounds (show logTest 1443 5000 (-124271365) (-124271361) by decide +kernel)
  have z6 := log_bounds (show logTest 1443 10000 (-193586083) (-193586079) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6]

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

theorem arch : Pair.ArchBound 2296 0 4648 3056 346 16397 4226 38675 q r := by
  exact @pairArch plan valid 4226 (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Rounded.Row23_0

namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded
open Nine FourPoint Row23_0
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000

theorem price23_0 {n : ℕ} {w : Quad}
    (hrank : PairRank 2296 0 4648 3056 346 4226 78400)
    (hin : JointSlots.Input n w) :
    397250000000 ≤ pairPrice 6944 5352 0 346 16397 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),2,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (t:=2) (C₀:=39725) (A:=38675) (B:=78400)
    (m₀:=2296) (m₁:=0) (m₂:=4648) (m₃:=3056) (k:=346) (h:=16397) (r:=4226)
    (q:=q) (ρ:=r) hrank arch (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    valid.rPos hne hside hin
  norm_num at hp
  exact hp

end Erdos699.Peaks.Eight.Hk.Next25.Rounded
