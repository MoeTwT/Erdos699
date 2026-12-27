module

public import Erdos699.EightFreshLines
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-pole upper bound for the powers of 2 and 7

The active lines are indexed by zero and one. The third line is
included with a supporting tangent at zero.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Fresh27b
open Polynomial Real Set Finset
open Arch (term grad Jp Vp log_bounds logTest tangent)
open Erdos699.Peaks.Eight.Hk (amplitudes)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def pole : Fin 4 → ℝ := Arch.pole
def q : Fin 3 → ℝ := ![16299/10000, 75417/10000, 17/2]
def r : Fin 3 → ℝ := ![16299/10000, 4583/10000, 1/2]
def s : Fin 3 → ℝ := ![53701/10000, 5417/10000, 1/2]
def ρ : Fin 3 → ℝ := ![2030732859/47915000, 283263897/343505000, 658361683/591180000]
def A : Fin 3 → ℕ := ![1381, 2891, 1489]
def W : Fin 4 → ℕ := ![2250, 4108, 3642, 0]
def f : Fin 3 → ℝ := ![26391/50000, 23609/50000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,564,14808,4400,32577,339⟩

theorem line_r_pos (i : Fin 3) : 0 < r i := by
  fin_cases i <;> norm_num [r]

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) pole W (A i) 564 := by
  fin_cases i
  · refine ⟨1,?_,by decide,?_⟩
    · norm_num [s,q,pole,Arch.pole]
    · norm_num [q,r,pole,Arch.pole,W,A,Fin.sum_univ_four]
  · refine ⟨1,?_,by decide,?_⟩
    · norm_num [s,q,pole,Arch.pole]
    · norm_num [q,r,pole,Arch.pole,W,A,Fin.sum_univ_four]
  · refine ⟨2,?_,by decide,?_⟩
    · norm_num [s,q,pole,Arch.pole]
    · norm_num [q,r,pole,Arch.pole,W,A,Fin.sum_univ_four]

def slopeAt (i : Fin 3) :=
  grad (plan.b i) (r i) (ρ i) (plan.α i) plan.μ (plan.μ*f i)
def intercept (i : Fin 3) := plan.value i (plan.μ*f i) - slopeAt i * (plan.μ*f i)
def commonSlope : ℝ := -674514/10000000
def offset : Fin 3 → ℝ := ![3990223/1000000000, 1651294/1000000000, 0]

private theorem line0 : intercept 0 ≤ offset 0 ∧ slopeAt 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 16299 10000 48851864 48851869 by decide +kernel)
  have z1 := log_bounds (show logTest 53701 10000 168084651 168084655 by decide +kernel)
  have z2 := log_bounds (show logTest 63701 10000 185161515 185161519 by decide +kernel)
  have z3 := log_bounds (show logTest 73701 10000 199743125 199743130 by decide +kernel)
  have z4 := log_bounds (show logTest 2030732859 47915000 374672338 374672345 by decide +kernel)
  have z5 := log_bounds (show logTest 3721131 125000000 (-351428612) (-351428605) by decide +kernel)
  have z6 := log_bounds (show logTest 30803869 125000000 (-140067347) (-140067340) by decide +kernel)
  have z7 := log_bounds (show logTest 13541369 62500000 (-152941722) (-152941715) by decide +kernel)
  have z8 := log_bounds (show logTest 1381 10000 (-197977724) (-197977720) by decide +kernel)
  have z9 := log_bounds (show logTest 13541369 125000000 (-222256440) (-222256433) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept, offset, commonSlope, slopeAt, LinePlan.value, term, grad, J, Jp, V, Vp,
    LinePlan.b, q, r, ρ, LinePlan.α, A, LinePlan.μ, Arch.pole, W, f, plan, Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line1 : intercept 1 ≤ offset 1 ∧ slopeAt 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 75417 10000 202044760 202044764 by decide +kernel)
  have z1 := log_bounds (show logTest 5417 10000 (-61304296) (-61304292) by decide +kernel)
  have z2 := log_bounds (show logTest 4583 10000 (-78023131) (-78023127) by decide +kernel)
  have z3 := log_bounds (show logTest 14583 10000 37727135 37727139 by decide +kernel)
  have z4 := log_bounds (show logTest 283263897 343505000 (-19282274) (-19282267) by decide +kernel)
  have z5 := log_bounds (show logTest 3328869 125000000 (-362568116) (-362568110) by decide +kernel)
  have z6 := log_bounds (show logTest 68946131 125000000 (-59498828) (-59498821) by decide +kernel)
  have z7 := log_bounds (show logTest 32808631 62500000 (-64447497) (-64447490) by decide +kernel)
  have z8 := log_bounds (show logTest 2891 10000 (-124098265) (-124098261) by decide +kernel)
  have z9 := log_bounds (show logTest 32808631 125000000 (-133762215) (-133762208) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept, offset, commonSlope, slopeAt, LinePlan.value, term, grad, J, Jp, V, Vp,
    LinePlan.b, q, r, ρ, LinePlan.α, A, LinePlan.μ, Arch.pole, W, f, plan, Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line2 : intercept 2 ≤ offset 2 ∧ slopeAt 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 17 2 214006615 214006617 by decide +kernel)
  have z1 := log_bounds (show logTest 3 2 40546510 40546512 by decide +kernel)
  have z2 := log_bounds (show logTest 1 2 (-69314719) (-69314717) by decide +kernel)
  have z3 := log_bounds (show logTest 658361683 591180000 10763388 10763395 by decide +kernel)
  have z5 := log_bounds (show logTest 1489 5000 (-121133318) (-121133314) by decide +kernel)
  have z6 := log_bounds (show logTest 1489 10000 (-190448036) (-190448032) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept, offset, commonSlope, slopeAt, LinePlan.value, term, grad, J, Jp, V, Vp,
    LinePlan.b, q, r, ρ, LinePlan.α, A, LinePlan.μ, Arch.pole, W, f, plan, Fin.sum_univ_four] at *
  linarith only [z2lo,z2hi,z0,z1,z2,z3,z5,z6]

private theorem lines (i : Fin 3) : intercept i ≤ offset i ∧ slopeAt i ≤ commonSlope := by
  fin_cases i
  · exact line0
  · exact line1
  · exact line2

private theorem shape (i : Fin 3) :
    0 < r i ∧ 0 < ρ i ∧ plan.μ < plan.α i ∧
      r i ^ 2 * plan.μ * (2 * plan.α i - plan.μ) ≤ ρ i ^ 2 * 4 * (plan.α i - plan.μ) ^ 2 ∧
      plan.μ * f i ∈ Icc 0 plan.μ := by
  fin_cases i <;> norm_num [r,ρ,LinePlan.α,LinePlan.μ,A,f,plan,Set.mem_Icc]

private theorem line_bound (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 plan.μ) :
    plan.value i t ≤ offset i + commonSlope*t := by
  obtain ⟨hr,hu,ha,hc,hf⟩ := shape i
  have hs : plan.value i t ≤ plan.value i (plan.μ*f i) + slopeAt i * (t-plan.μ*f i) :=
    tangent (plan.b i) hr hu ha hc hf ht
  obtain ⟨hi,hl⟩ := lines i
  unfold intercept at hi
  linarith only [hs,hi,mul_le_mul_of_nonneg_right hl ht.1]

private theorem support (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = plan.μ) :
    ∑ i, plan.value i (t i) ≤ plan.μ * (plan.main/1000000) := by
  have hu (i : Fin 3) : t i ≤ plan.μ :=
    (single_le_sum (f:=t) (fun j _ => ht j) (mem_univ i)).trans_eq hs
  refine (sum_le_sum (s:=univ) (fun i _ => line_bound i ⟨ht i,hu i⟩)).trans ?_
  rw [sum_add_distrib, ← mul_sum, hs]
  norm_num [Fin.sum_univ_three,offset,commonSlope,LinePlan.μ,plan]

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,line_r_pos,?_,?_,?_,?_,decay,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,support⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [q,plan] at h
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [q,ρ,plan]
  · intro i
    fin_cases i <;> norm_num [ρ,plan]
  · intro i
    fin_cases i <;> norm_num [q,plan]
  · intro i
    fin_cases i <;> norm_num [s,plan]
  · intro i
    fin_cases i <;> norm_num [q,s,plan]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [q,s,plan]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [r,q,Arch.pole,plan]

theorem minor_log {n R : ℕ} {m : Fin 4 → ℕ} (D P : ℂ[X])
    (e : Fin (564*R) ↪ Fin (564*R+2))
    (hn : 2 ≤ n) (hR : 4400 ≤ R) (hu : log n < 14808*((R:ℝ)+1))
    (h0 : m 0 = 2250*R) (h1 : m 1 = 4108*R) (h2 : m 2 = 3642*R) (h3 : m 3 = 0)
    (ht : ∀ Q : ℂ[X], Q.natDegree ≤ 2*(564*R) → ∃ i : Fin 3, ∃ y : ℝ,
      ‖((Q*P) %ₘ D).coeff (D.natDegree-1)‖ ≤
        ‖lineSample (q i) (r i) (amplitudes n i) pole m y * Q.eval (linePoint (q i) y)‖)
    (hne : ((hankel D P (564*R)).submatrix id e).det ≠ 0) :
    log ‖((hankel D P (564*R)).submatrix id e).det‖ ≤
      (32916/1000000) * ((564*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) := by
  have hm (j : Fin 4) : m j = plan.W j * R := by
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · change m 3 = 0 * R
      rw [zero_mul]
      exact h3
  have hb := LinePlan.minor_log valid (n:=n) (R:=R) D P e hn hR hu hm ht hne
  rw [show plan.main+plan.fee = 32916 by decide, Nat.cast_ofNat] at hb
  exact hb

end Erdos699.Peaks.Eight.FourPoint.Fresh27b
