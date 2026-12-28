module

public import Erdos699.EightNext25PairReal
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified three-line estimate for row 23_4

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded.Row23_4
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![18321/10000, 85991/10000, 19/2]
def r : Fin 3 → ℝ := ![18321/10000, 4009/10000, 1/2]
def s : Fin 3 → ℝ := ![61679/10000, 5991/10000, 1/2]
def ρ : Fin 3 → ℝ := ![518886793/9009000, 60963903/76679000, 690801111/676700000]
def A : Fin 3 → ℕ := ![1412, 2490, 1574]
def W : Fin 4 → ℕ := ![2262, 0, 4568, 3170]
def f : Fin 3 → ℝ := ![70773/100000, 29227/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,267,16627,3900,53644,429⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) Arch.pole W (A i) 267 := by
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

def commonSlope : ℝ := -197815/10000000
def offset : Fin 3 → ℝ := ![1777885/1000000000, 182532/1000000000, 0]

private theorem line0 : pairIntercept plan f 0 ≤ offset 0 ∧ pairSlope plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 18321 10000 60546283 60546287 by decide +kernel)
  have z1 := log_bounds (show logTest 51679 10000 164246640 164246644 by decide +kernel)
  have z2 := log_bounds (show logTest 61679 10000 181935840 181935845 by decide +kernel)
  have z3 := log_bounds (show logTest 71679 10000 196961270 196961275 by decide +kernel)
  have z4 := log_bounds (show logTest 518886793 9009000 405346162 405346169 by decide +kernel)
  have z5 := log_bounds (show logTest 18896391 1000000000 (-396878436) (-396878429) by decide +kernel)
  have z6 := log_bounds (show logTest 263503609 1000000000 (-133368825) (-133368818) by decide +kernel)
  have z7 := log_bounds (show logTest 122303609 500000000 (-140810158) (-140810151) by decide +kernel)
  have z8 := log_bounds (show logTest 353 2500 (-195757797) (-195757794) by decide +kernel)
  have z9 := log_bounds (show logTest 122303609 1000000000 (-210124876) (-210124869) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line1 : pairIntercept plan f 1 ≤ offset 1 ∧ pairSlope plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 85991 10000 215165753 215165757 by decide +kernel)
  have z1 := log_bounds (show logTest 15991 10000 46944095 46944099 by decide +kernel)
  have z2 := log_bounds (show logTest 5991 10000 (-51232677) (-51232673) by decide +kernel)
  have z3 := log_bounds (show logTest 4009 10000 (-91404328) (-91404324) by decide +kernel)
  have z4 := log_bounds (show logTest 60963903 76679000 (-22934598) (-22934591) by decide +kernel)
  have z5 := log_bounds (show logTest 7803609 1000000000 (-485316899) (-485316892) by decide +kernel)
  have z6 := log_bounds (show logTest 490196391 1000000000 (-71294921) (-71294913) by decide +kernel)
  have z7 := log_bounds (show logTest 241196391 500000000 (-72899663) (-72899656) by decide +kernel)
  have z8 := log_bounds (show logTest 249 1000 (-139030240) (-139030236) by decide +kernel)
  have z9 := log_bounds (show logTest 241196391 1000000000 (-142214381) (-142214374) by decide +kernel)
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
  have z4 := log_bounds (show logTest 690801111 676700000 2062387 2062395 by decide +kernel)
  have z5 := log_bounds (show logTest 787 2500 (-115581778) (-115581774) by decide +kernel)
  have z6 := log_bounds (show logTest 787 5000 (-184896496) (-184896492) by decide +kernel)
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

theorem arch : Pair.ArchBound 2262 0 4568 3170 267 16627 4168 54073 q r := by
  exact @pairArch plan valid 4168 (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Rounded.Row23_4

namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded
open Nine FourPoint Row23_4
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000

theorem price23_4 {n : ℕ} {w : Quad}
    (hrank : PairRank 2262 0 4568 3170 267 4168 85700)
    (hin : JointSlots.Input n w) :
    316270000000 ≤ pairPrice 6830 5432 0 267 16627 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),2,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (t:=2) (C₀:=31627) (A:=54073) (B:=85700)
    (m₀:=2262) (m₁:=0) (m₂:=4568) (m₃:=3170) (k:=267) (h:=16627) (r:=4168)
    (q:=q) (ρ:=r) hrank arch (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    valid.rPos hne hside hin
  norm_num at hp
  exact hp

end Erdos699.Peaks.Eight.Hk.Next25.Rounded
