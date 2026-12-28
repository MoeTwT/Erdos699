module

public import Erdos699.EightNext25PairReal
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified three-line estimate for row 27_1

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded.Row27_1
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![16039/10000, 3741/500, 17/2]
def r : Fin 3 → ℝ := ![16039/10000, 241/500, 1/2]
def s : Fin 3 → ℝ := ![53961/10000, 241/500, 1/2]
def ρ : Fin 3 → ℝ := ![4053596541/101800000, 29919529/34480500, 35101149/29390500]
def A : Fin 3 → ℕ := ![1346, 3081, 1717]
def W : Fin 4 → ℕ := ![2206, 3687, 4107, 0]
def f : Fin 3 → ℝ := ![53868/100000, 46132/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,545,15188,4400,52139,348⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) Arch.pole W (A i) 545 := by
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

def commonSlope : ℝ := -460006/10000000
def offset : Fin 3 → ℝ := ![3834479/1000000000, 1514030/1000000000, 0]

private theorem line0 : pairIntercept plan f 0 ≤ offset 0 ∧ pairSlope plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 16039 10000 47243814 47243819 by decide +kernel)
  have z1 := log_bounds (show logTest 53961 10000 168567645 168567649 by decide +kernel)
  have z2 := log_bounds (show logTest 63961 10000 185568841 185568845 by decide +kernel)
  have z3 := log_bounds (show logTest 73961 10000 200095281 200095286 by decide +kernel)
  have z4 := log_bounds (show logTest 4053596541 101800000 368434966 368434973 by decide +kernel)
  have z5 := log_bounds (show logTest 1467903 50000000 (-352818818) (-352818812) by decide +kernel)
  have z6 := log_bounds (show logTest 11992097 50000000 (-142777519) (-142777512) by decide +kernel)
  have z7 := log_bounds (show logTest 5262097 25000000 (-155834624) (-155834618) by decide +kernel)
  have z8 := log_bounds (show logTest 673 5000 (-200544788) (-200544784) by decide +kernel)
  have z9 := log_bounds (show logTest 5262097 50000000 (-225149342) (-225149336) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line1 : pairIntercept plan f 1 ≤ offset 1 ∧ pairSlope plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 3741 500 201250012 201250016 by decide +kernel)
  have z1 := log_bounds (show logTest 241 500 (-72981118) (-72981115) by decide +kernel)
  have z2 := log_bounds (show logTest 259 500 (-65778005) (-65778002) by decide +kernel)
  have z3 := log_bounds (show logTest 759 500 41739366 41739370 by decide +kernel)
  have z4 := log_bounds (show logTest 29919529 34480500 (-14188257) (-14188250) by decide +kernel)
  have z5 := log_bounds (show logTest 1257097 50000000 (-368321794) (-368321788) by decide +kernel)
  have z6 := log_bounds (show logTest 29552903 50000000 (-52584106) (-52584099) by decide +kernel)
  have z7 := log_bounds (show logTest 14147903 25000000 (-56930944) (-56930938) by decide +kernel)
  have z8 := log_bounds (show logTest 3081 10000 (-117733089) (-117733085) by decide +kernel)
  have z9 := log_bounds (show logTest 14147903 50000000 (-126245662) (-126245656) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line2 : pairIntercept plan f 2 ≤ offset 2 ∧ pairSlope plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 17 2 214006615 214006617 by decide +kernel)
  have z1 := log_bounds (show logTest 3 2 40546510 40546512 by decide +kernel)
  have z2 := log_bounds (show logTest 1 2 (-69314719) (-69314717) by decide +kernel)
  have z3 := log_bounds (show logTest 35101149 29390500 17756234 17756240 by decide +kernel)
  have z4 := log_bounds (show logTest 1717 5000 (-106885935) (-106885931) by decide +kernel)
  have z5 := log_bounds (show logTest 1717 10000 (-176200653) (-176200649) by decide +kernel)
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

theorem arch : Pair.ArchBound 2206 3687 4107 0 545 15188 4563 52487 q r := by
  exact @pairArch plan valid 4563 (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Rounded.Row27_1

namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded
open Nine FourPoint Row27_1
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000

theorem price27_1 {n : ℕ} {w : Quad}
    (hrank : PairRank 2206 3687 4107 0 545 4563 102500)
    (hin : JointSlots.Input n w) :
    500130000000 ≤ pairPrice 6313 0 5893 545 15188 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),1,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (t:=1) (C₀:=50013) (A:=52487) (B:=102500)
    (m₀:=2206) (m₁:=3687) (m₂:=4107) (m₃:=0) (k:=545) (h:=15188) (r:=4563)
    (q:=q) (ρ:=r) hrank arch (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    valid.rPos hne hside hin
  norm_num at hp
  exact hp

end Erdos699.Peaks.Eight.Hk.Next25.Rounded
