module

public import Erdos699.EightNext25PairReal
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified three-line estimate for row 27_3

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded.Row27_3
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![15549/10000, 74941/10000, 17/2]
def r : Fin 3 → ℝ := ![15549/10000, 4941/10000, 1/2]
def s : Fin 3 → ℝ := ![54451/10000, 4941/10000, 1/2]
def ρ : Fin 3 → ℝ := ![257802112/6286875, 37339008/43406875, 698607609/593920000]
def A : Fin 3 → ℕ := ![1306, 3503, 1894]
def W : Fin 4 → ℕ := ![2121, 3828, 4051, 0]
def f : Fin 3 → ℝ := ![52794/100000, 47206/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,347,15712,4400,84775,360⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) Arch.pole W (A i) 347 := by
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

def commonSlope : ℝ := 180219/10000000
def offset : Fin 3 → ℝ := ![1602910/1000000000, 713363/1000000000, 0]

private theorem line0 : pairIntercept plan f 0 ≤ offset 0 ∧ pairSlope plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 15549 10000 44141121 44141126 by decide +kernel)
  have z1 := log_bounds (show logTest 54451 10000 169471610 169471614 by decide +kernel)
  have z2 := log_bounds (show logTest 64451 10000 186332013 186332017 by decide +kernel)
  have z3 := log_bounds (show logTest 74451 10000 200755607 200755612 by decide +kernel)
  have z4 := log_bounds (show logTest 257802112 6286875 371372812 371372819 by decide +kernel)
  have z5 := log_bounds (show logTest 9159759 500000000 (-399978826) (-399978820) by decide +kernel)
  have z6 := log_bounds (show logTest 121440241 500000000 (-141518584) (-141518576) by decide +kernel)
  have z7 := log_bounds (show logTest 56140241 250000000 (-149360809) (-149360802) by decide +kernel)
  have z8 := log_bounds (show logTest 653 5000 (-203561608) (-203561604) by decide +kernel)
  have z9 := log_bounds (show logTest 56140241 500000000 (-218675527) (-218675520) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line1 : pairIntercept plan f 1 ≤ offset 1 ∧ pairSlope plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 74941 10000 201411602 201411607 by decide +kernel)
  have z1 := log_bounds (show logTest 4941 10000 (-70501737) (-70501733) by decide +kernel)
  have z2 := log_bounds (show logTest 5059 10000 (-68141628) (-68141624) by decide +kernel)
  have z3 := log_bounds (show logTest 15059 10000 40939071 40939075 by decide +kernel)
  have z4 := log_bounds (show logTest 37339008 43406875 (-15057930) (-15057923) by decide +kernel)
  have z5 := log_bounds (show logTest 8190241 500000000 (-411166481) (-411166474) by decide +kernel)
  have z6 := log_bounds (show logTest 342109759 500000000 (-37947652) (-37947644) by decide +kernel)
  have z7 := log_bounds (show logTest 166959759 250000000 (-40370813) (-40370806) by decide +kernel)
  have z8 := log_bounds (show logTest 3503 10000 (-104896537) (-104896533) by decide +kernel)
  have z9 := log_bounds (show logTest 166959759 500000000 (-109685532) (-109685524) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line2 : pairIntercept plan f 2 ≤ offset 2 ∧ pairSlope plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 17 2 214006615 214006617 by decide +kernel)
  have z1 := log_bounds (show logTest 3 2 40546510 40546512 by decide +kernel)
  have z2 := log_bounds (show logTest 1 2 (-69314719) (-69314717) by decide +kernel)
  have z3 := log_bounds (show logTest 698607609 593920000 16234456 16234463 by decide +kernel)
  have z4 := log_bounds (show logTest 947 2500 (-97074693) (-97074690) by decide +kernel)
  have z5 := log_bounds (show logTest 947 5000 (-166389412) (-166389408) by decide +kernel)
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

theorem arch : Pair.ArchBound 2121 3828 4051 0 347 15712 4411 85135 q r := by
  exact @pairArch plan valid 4411 (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Rounded.Row27_3

namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded
open Nine FourPoint Row27_3
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000

theorem price27_3 {n : ℕ} {w : Quad}
    (hrank : PairRank 2121 3828 4051 0 347 4411 129000)
    (hin : JointSlots.Input n w) :
    438650000000 ≤ pairPrice 6172 0 5949 347 15712 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),1,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (t:=1) (C₀:=43865) (A:=85135) (B:=129000)
    (m₀:=2121) (m₁:=3828) (m₂:=4051) (m₃:=0) (k:=347) (h:=15712) (r:=4411)
    (q:=q) (ρ:=r) hrank arch (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    valid.rPos hne hside hin
  norm_num at hp
  exact hp

end Erdos699.Peaks.Eight.Hk.Next25.Rounded
