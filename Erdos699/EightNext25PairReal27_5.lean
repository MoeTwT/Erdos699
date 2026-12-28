module

public import Erdos699.EightNext25PairReal
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified three-line estimate for row 27_5

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded.Row27_5
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![7853/5000, 18721/2500, 17/2]
def r : Fin 3 → ℝ := ![7853/5000, 1221/2500, 1/2]
def s : Fin 3 → ℝ := ![27147/5000, 1221/2500, 1/2]
def ρ : Fin 3 → ℝ := ![113907787/2810000, 24943527/28872500, 29207421/24657500]
def A : Fin 3 → ℕ := ![1318, 3291, 1797]
def W : Fin 4 → ℕ := ![2155, 3765, 4080, 0]
def f : Fin 3 → ℝ := ![53559/100000, 46441/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,455,15481,4400,70383,354⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) Arch.pole W (A i) 455 := by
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

def commonSlope : ℝ := -141330/10000000
def offset : Fin 3 → ℝ := ![2726132/1000000000, 1119288/1000000000, 0]

private theorem line0 : pairIntercept plan f 0 ≤ offset 0 ∧ pairSlope plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 7853 5000 45145769 45145773 by decide +kernel)
  have z1 := log_bounds (show logTest 27147 5000 169182861 169182865 by decide +kernel)
  have z2 := log_bounds (show logTest 32147 5000 186088120 186088124 by decide +kernel)
  have z3 := log_bounds (show logTest 37147 5000 200544508 200544512 by decide +kernel)
  have z4 := log_bounds (show logTest 113907787 2810000 370220472 370220478 by decide +kernel)
  have z5 := log_bounds (show logTest 4873869 200000000 (-371442932) (-371442926) by decide +kernel)
  have z6 := log_bounds (show logTest 47846131 200000000 (-143032714) (-143032707) by decide +kernel)
  have z7 := log_bounds (show logTest 21486131 100000000 (-153776256) (-153776250) by decide +kernel)
  have z8 := log_bounds (show logTest 659 5000 (-202646967) (-202646964) by decide +kernel)
  have z9 := log_bounds (show logTest 21486131 200000000 (-223090974) (-223090968) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line1 : pairIntercept plan f 1 ≤ offset 1 ∧ pairSlope plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 18721 2500 201335514 201335518 by decide +kernel)
  have z1 := log_bounds (show logTest 1221 2500 (-71662055) (-71662052) by decide +kernel)
  have z2 := log_bounds (show logTest 1279 2500 (-67021223) (-67021219) by decide +kernel)
  have z3 := log_bounds (show logTest 3779 2500 41316867 41316871 by decide +kernel)
  have z4 := log_bounds (show logTest 24943527 28872500 (-14627527) (-14627520) by decide +kernel)
  have z5 := log_bounds (show logTest 4226131 200000000 (-385703048) (-385703042) by decide +kernel)
  have z6 := log_bounds (show logTest 127413869 200000000 (-45087680) (-45087673) by decide +kernel)
  have z7 := log_bounds (show logTest 61593869 100000000 (-48460788) (-48460782) by decide +kernel)
  have z8 := log_bounds (show logTest 3291 10000 (-111139364) (-111139360) by decide +kernel)
  have z9 := log_bounds (show logTest 61593869 200000000 (-117775506) (-117775500) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line2 : pairIntercept plan f 2 ≤ offset 2 ∧ pairSlope plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 17 2 214006615 214006617 by decide +kernel)
  have z1 := log_bounds (show logTest 3 2 40546510 40546512 by decide +kernel)
  have z2 := log_bounds (show logTest 1 2 (-69314719) (-69314717) by decide +kernel)
  have z3 := log_bounds (show logTest 29207421 24657500 16934168 16934174 by decide +kernel)
  have z4 := log_bounds (show logTest 1797 5000 (-102331932) (-102331929) by decide +kernel)
  have z5 := log_bounds (show logTest 1797 10000 (-171646650) (-171646647) by decide +kernel)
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

theorem arch : Pair.ArchBound 2155 3765 4080 0 455 15481 4477 70737 q r := by
  exact @pairArch plan valid 4477 (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Rounded.Row27_5

namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded
open Nine FourPoint Row27_5
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000

theorem price27_5 {n : ℕ} {w : Quad}
    (hrank : PairRank 2155 3765 4080 0 455 4477 114450)
    (hin : JointSlots.Input n w) :
    437130000000 ≤ pairPrice 6235 0 5920 455 15481 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),1,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (t:=1) (C₀:=43713) (A:=70737) (B:=114450)
    (m₀:=2155) (m₁:=3765) (m₂:=4080) (m₃:=0) (k:=455) (h:=15481) (r:=4477)
    (q:=q) (ρ:=r) hrank arch (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    valid.rPos hne hside hin
  norm_num at hp
  exact hp

end Erdos699.Peaks.Eight.Hk.Next25.Rounded
