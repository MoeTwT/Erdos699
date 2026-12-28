module

public import Erdos699.EightNext25PairReal
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-line estimate for placement 0162, parameter 5

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x5
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![457/250, 86061/10000, 19/2]
def r : Fin 3 → ℝ := ![457/250, 3939/10000, 1/2]
def s : Fin 3 → ℝ := ![1543/250, 6061/10000, 1/2]
def ρ : Fin 3 → ℝ := ![9285997/159625, 86556337/109600000, 1224643/1210375]
def A : Fin 3 → ℕ := ![1410, 2413, 1527]
def W : Fin 4 → ℕ := ![2265, 0, 4619, 3116]
def f : Fin 3 → ℝ := ![14111/20000, 5889/20000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,290,16593,4177,51346,400⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) Arch.pole W (A i) 290 := by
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

def commonSlope : ℝ := -274371/10000000
def offset : Fin 3 → ℝ := ![517487/250000000, 10737/50000000, 0]

private theorem line0 : pairIntercept plan f 0 ≤ offset 0 ∧ pairSlope plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 457 250 60322246 60322249 by decide +kernel)
  have z1 := log_bounds (show logTest 1543 250 182002292 182002295 by decide +kernel)
  have z2 := log_bounds (show logTest 1793 250 197018454 197018457 by decide +kernel)
  have z3 := log_bounds (show logTest 9285997 159625 406343550 406343556 by decide +kernel)
  have z4 := log_bounds (show logTest 409219 20000000 (-388923712) (-388923706) by decide +kernel)
  have z5 := log_bounds (show logTest 5230781 20000000 (-134117171) (-134117164) by decide +kernel)
  have z6 := log_bounds (show logTest 2410781 10000000 (-142263436) (-142263430) by decide +kernel)
  have z7 := log_bounds (show logTest 141 1000 (-195899540) (-195899537) by decide +kernel)
  have z8 := log_bounds (show logTest 2410781 20000000 (-211578154) (-211578148) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : pairIntercept plan f 1 ≤ offset 1 ∧ pairSlope plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 86061 10000 215247123 215247128 by decide +kernel)
  have z1 := log_bounds (show logTest 6061 10000 (-50071031) (-50071027) by decide +kernel)
  have z2 := log_bounds (show logTest 3939 10000 (-93165823) (-93165819) by decide +kernel)
  have z3 := log_bounds (show logTest 86556337 109600000 (-23604191) (-23604184) by decide +kernel)
  have z4 := log_bounds (show logTest 170781 20000000 (-476310555) (-476310549) by decide +kernel)
  have z5 := log_bounds (show logTest 9481219 20000000 (-74641941) (-74641935) by decide +kernel)
  have z6 := log_bounds (show logTest 4655219 10000000 (-76459617) (-76459611) by decide +kernel)
  have z7 := log_bounds (show logTest 2413 10000 (-142171433) (-142171429) by decide +kernel)
  have z8 := log_bounds (show logTest 4655219 20000000 (-145774335) (-145774329) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : pairIntercept plan f 2 ≤ offset 2 ∧ pairSlope plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 19 2 225129179 225129181 by decide +kernel)
  have z1 := log_bounds (show logTest 3 2 40546510 40546512 by decide +kernel)
  have z2 := log_bounds (show logTest 1 2 (-69314719) (-69314717) by decide +kernel)
  have z3 := log_bounds (show logTest 1224643 1210375 1171911 1171917 by decide +kernel)
  have z4 := log_bounds (show logTest 1527 5000 (-118613290) (-118613287) by decide +kernel)
  have z5 := log_bounds (show logTest 1527 10000 (-187928009) (-187928005) by decide +kernel)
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

theorem arch : Pair.ArchBound 2265 0 4619 3116 290 16593 4177 51746 q r := by
  exact @pairArch plan valid 4177 (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x5

namespace Erdos699.Peaks.Eight.Ord0162
open Nine FourPoint Hk Hk.Next25 Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x5
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

theorem price5 {n : ℕ} {w : Quad}
    (hrank : PairRank 2265 0 4619 3116 290 4177 82141)
    (hin : JointSlots.Input n w) :
    303680000000 ≤ pairPrice 6884 5381 0 290 16593 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),2,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (t:=2) (C₀:=30368) (A:=51746) (B:=82141)
    (m₀:=2265) (m₁:=0) (m₂:=4619) (m₃:=3116) (k:=290) (h:=16593) (r:=4177)
    (q:=q) (ρ:=r) hrank arch (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    valid.rPos hne hside hin
  norm_num at hp
  exact hp

end Erdos699.Peaks.Eight.Ord0162
