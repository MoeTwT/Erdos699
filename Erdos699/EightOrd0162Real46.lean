module

public import Erdos699.EightNext25PairReal
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-line estimate for placement 0162, parameter 46

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x46
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![3541/2000, 42787/5000, 19/2]
def r : Fin 3 → ℝ := ![3541/2000, 2213/5000, 1/2]
def s : Fin 3 → ℝ := ![12459/2000, 2787/5000, 1/2]
def ρ : Fin 3 → ℝ := ![349728957/6284000, 106622199/128825000, 8095363/7541000]
def A : Fin 3 → ℕ := ![1320, 2764, 1442]
def W : Fin 4 → ℕ := ![2175, 0, 4273, 3552]
def f : Fin 3 → ℝ := ![67/125, 58/125, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,574,16037,4321,28229,374⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) Arch.pole W (A i) 574 := by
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

def commonSlope : ℝ := -772705/10000000
def offset : Fin 3 → ℝ := ![4394331/1000000000, 1661311/1000000000, 0]

private theorem line0 : pairIntercept plan f 0 ≤ offset 0 ∧ pairSlope plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 3541 2000 57126198 57126201 by decide +kernel)
  have z1 := log_bounds (show logTest 12459 2000 182929605 182929609 by decide +kernel)
  have z2 := log_bounds (show logTest 14459 2000 197816986 197816990 by decide +kernel)
  have z3 := log_bounds (show logTest 349728957 6284000 401915169 401915176 by decide +kernel)
  have z4 := log_bounds (show logTest 19229 625000 (-348133212) (-348133207) by decide +kernel)
  have z5 := log_bounds (show logTest 145771 625000 (-145571478) (-145571473) by decide +kernel)
  have z6 := log_bounds (show logTest 63271 312500 (-159717741) (-159717736) by decide +kernel)
  have z7 := log_bounds (show logTest 33 250 (-202495337) (-202495334) by decide +kernel)
  have z8 := log_bounds (show logTest 63271 625000 (-229032459) (-229032454) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : pairIntercept plan f 1 ≤ offset 1 ∧ pairSlope plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 42787 5000 214679638 214679643 by decide +kernel)
  have z1 := log_bounds (show logTest 2787 5000 (-58447218) (-58447214) by decide +kernel)
  have z2 := log_bounds (show logTest 2213 5000 (-81508887) (-81508883) by decide +kernel)
  have z3 := log_bounds (show logTest 106622199 128825000 (-18916319) (-18916312) by decide +kernel)
  have z4 := log_bounds (show logTest 8323 312500 (-362558173) (-362558168) by decide +kernel)
  have z5 := log_bounds (show logTest 164427 312500 (-64213779) (-64213774) by decide +kernel)
  have z6 := log_bounds (show logTest 39026 78125 (-69408204) (-69408199) by decide +kernel)
  have z7 := log_bounds (show logTest 691 2500 (-128590620) (-128590617) by decide +kernel)
  have z8 := log_bounds (show logTest 19513 78125 (-138722922) (-138722918) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [pairIntercept,offset,commonSlope,pairSlope,LinePlan.value,term,grad,J,Jp,V,Vp,
    LinePlan.b,q,r,ρ,LinePlan.α,A,LinePlan.μ,Arch.pole,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : pairIntercept plan f 2 ≤ offset 2 ∧ pairSlope plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 19 2 225129179 225129181 by decide +kernel)
  have z1 := log_bounds (show logTest 3 2 40546510 40546512 by decide +kernel)
  have z2 := log_bounds (show logTest 1 2 (-69314719) (-69314717) by decide +kernel)
  have z3 := log_bounds (show logTest 8095363 7541000 7093660 7093666 by decide +kernel)
  have z4 := log_bounds (show logTest 721 2500 (-124340689) (-124340686) by decide +kernel)
  have z5 := log_bounds (show logTest 721 5000 (-193655407) (-193655404) by decide +kernel)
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

theorem arch : Pair.ArchBound 2175 0 4273 3552 574 16037 4321 28603 q r := by
  exact @pairArch plan valid 4321 (by decide)

end Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x46

namespace Erdos699.Peaks.Eight.Ord0162
open Nine FourPoint Hk Hk.Next25 Erdos699.Peaks.Eight.Hk.Next25.Rounded.Real0162x46
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

theorem price46 {n : ℕ} {w : Quad}
    (hrank : PairRank 2175 0 4273 3552 574 4321 82278)
    (hin : JointSlots.Input n w) :
    536340000000 ≤ pairPrice 6448 5727 0 574 16037 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),2,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,q,Arch.q,Arch.pole]
  have hp := Pair.price_lower (t:=2) (C₀:=53634) (A:=28603) (B:=82278)
    (m₀:=2175) (m₁:=0) (m₂:=4273) (m₃:=3552) (k:=574) (h:=16037) (r:=4321)
    (q:=q) (ρ:=r) hrank arch (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    valid.rPos hne hside hin
  norm_num at hp
  exact hp

end Erdos699.Peaks.Eight.Ord0162
