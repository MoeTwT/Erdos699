module

public import Erdos699.EightNext25PairReal
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-line estimate for placement 0162, parameter 49

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x49
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![3329/2000, 17323/2000, 19/2]
def r : Fin 3 → ℝ := ![3329/2000, 677/2000, 1/2]
def s : Fin 3 → ℝ := ![12671/2000, 1323/2000, 1/2]
def ρ : Fin 3 → ℝ := ![109649987/1677000, 11733969/15671000, 26280267/27988000]
def A : Fin 3 → ℕ := ![1251, 1959, 1252]
def W : Fin 4 → ℕ := ![2065, 0, 5138, 2797]
def f : Fin 3 → ℝ := ![26793/50000, 23207/50000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,434,16221,4272,32177,382⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) Arch.pole W (A i) 434 := by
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

def commonSlope : ℝ := -533541/10000000
def offset : Fin 3 → ℝ := ![270817/100000000, 125483/125000000, 0]

private theorem line0 : pairIntercept plan f 0 ≤ offset 0 ∧ pairSlope plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 3329 2000 50952476 50952480 by decide +kernel)
  have z1 := log_bounds (show logTest 12671 2000 184616872 184616876 by decide +kernel)
  have z2 := log_bounds (show logTest 14671 2000 199272556 199272560 by decide +kernel)
  have z3 := log_bounds (show logTest 109649987 1677000 418028684 418028690 by decide +kernel)
  have z4 := log_bounds (show logTest 5814081 250000000 (-376117822) (-376117815) by decide +kernel)
  have z5 := log_bounds (show logTest 56735919 250000000 (-148305345) (-148305338) by decide +kernel)
  have z6 := log_bounds (show logTest 25460919 125000000 (-159116908) (-159116902) by decide +kernel)
  have z7 := log_bounds (show logTest 1251 10000 (-207864188) (-207864184) by decide +kernel)
  have z8 := log_bounds (show logTest 25460919 250000000 (-228431626) (-228431620) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : pairIntercept plan f 1 ≤ offset 1 ∧ pairSlope plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 17323 2000 215888790 215888794 by decide +kernel)
  have z1 := log_bounds (show logTest 1323 2000 (-41324531) (-41324528) by decide +kernel)
  have z2 := log_bounds (show logTest 677 2000 (-108323120) (-108323117) by decide +kernel)
  have z3 := log_bounds (show logTest 11733969 15671000 (-28932393) (-28932387) by decide +kernel)
  have z4 := log_bounds (show logTest 5035919 250000000 (-390486492) (-390486485) by decide +kernel)
  have z5 := log_bounds (show logTest 92914081 250000000 (-98978575) (-98978568) by decide +kernel)
  have z6 := log_bounds (show logTest 43939081 125000000 (-104550962) (-104550955) by decide +kernel)
  have z7 := log_bounds (show logTest 1959 10000 (-163015097) (-163015093) by decide +kernel)
  have z8 := log_bounds (show logTest 43939081 250000000 (-173865680) (-173865673) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : pairIntercept plan f 2 ≤ offset 2 ∧ pairSlope plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 19 2 225129179 225129181 by decide +kernel)
  have z1 := log_bounds (show logTest 3 2 40546510 40546512 by decide +kernel)
  have z2 := log_bounds (show logTest 1 2 (-69314719) (-69314717) by decide +kernel)
  have z3 := log_bounds (show logTest 26280267 27988000 (-6295753) (-6295746) by decide +kernel)
  have z4 := log_bounds (show logTest 313 1250 (-138469566) (-138469562) by decide +kernel)
  have z5 := log_bounds (show logTest 313 2500 (-207784284) (-207784280) by decide +kernel)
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

theorem arch : Pair.ArchBound 2065 0 5138 2797 434 16221 4272 32559 q r := by
  exact @pairArch plan valid 4272 (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x49

namespace Erdos699.Peaks.Eight.Ord0162
open Nine FourPoint Hk Hk.Next25 Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x49
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

theorem price49 {n : ℕ} {w : Quad}
    (hrank : PairRank 2065 0 5138 2797 434 4272 59189)
    (hin : JointSlots.Input n w) :
    265920000000 ≤ pairPrice 7203 4862 0 434 16221 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),2,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (t:=2) (C₀:=26592) (A:=32559) (B:=59189)
    (m₀:=2065) (m₁:=0) (m₂:=5138) (m₃:=2797) (k:=434) (h:=16221) (r:=4272)
    (q:=q) (ρ:=r) hrank arch (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    valid.rPos hne hside hin
  norm_num at hp
  exact hp

end Erdos699.Peaks.Eight.Ord0162
