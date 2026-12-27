module

public import Erdos699.EightFreshLines
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-pole upper bound for the powers of 2 and 3

The active lines are indexed by zero and one. The third line is
included with a supporting tangent at zero.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Fresh23f
open Polynomial Real Set Finset
open Arch (term grad Jp Vp log_bounds logTest tangent)
open Erdos699.Peaks.Eight.Hk (amplitudes)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def pole : Fin 4 → ℝ := Arch.pole
def q : Fin 3 → ℝ := ![1857/1000, 861/100, 19/2]
def r : Fin 3 → ℝ := ![1857/1000, 39/100, 1/2]
def s : Fin 3 → ℝ := ![6143/1000, 61/100, 1/2]
def ρ : Fin 3 → ℝ := ![51613179/890000, 601017/764300, 680227/675300]
def A : Fin 3 → ℕ := ![1435, 2357, 1483]
def W : Fin 4 → ℕ := ![2298, 0, 4624, 3078]
def f : Fin 3 → ℝ := ![34059/50000, 15941/50000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,316,16348,3900,34535,422⟩

theorem line_r_pos (i : Fin 3) : 0 < r i := by
  fin_cases i <;> norm_num [r]

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) pole W (A i) 316 := by
  fin_cases i
  · refine ⟨2,?_,by decide,?_⟩
    · norm_num [s,q,pole,Arch.pole]
    · norm_num [q,r,pole,Arch.pole,W,A,Fin.sum_univ_four]
  · refine ⟨2,?_,by decide,?_⟩
    · norm_num [s,q,pole,Arch.pole]
    · norm_num [q,r,pole,Arch.pole,W,A,Fin.sum_univ_four]
  · refine ⟨3,?_,by decide,?_⟩
    · norm_num [s,q,pole,Arch.pole]
    · norm_num [q,r,pole,Arch.pole,W,A,Fin.sum_univ_four]

def slopeAt (i : Fin 3) :=
  grad (plan.b i) (r i) (ρ i) (plan.α i) plan.μ (plan.μ*f i)
def intercept (i : Fin 3) := plan.value i (plan.μ*f i) - slopeAt i * (plan.μ*f i)
def commonSlope : ℝ := -465657/10000000
def offset : Fin 3 → ℝ := ![2273185/1000000000, 289547/1000000000, 0]

private theorem line0 : intercept 0 ≤ offset 0 ∧ slopeAt 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 1857 1000 61896227 61896230 by decide +kernel)
  have z1 := log_bounds (show logTest 5143 1000 163763655 163763659 by decide +kernel)
  have z2 := log_bounds (show logTest 6143 1000 181531320 181531324 by decide +kernel)
  have z3 := log_bounds (show logTest 7143 1000 196613284 196613288 by decide +kernel)
  have z4 := log_bounds (show logTest 51613179 890000 406031083 406031089 by decide +kernel)
  have z5 := log_bounds (show logTest 2690661 125000000 (-383852688) (-383852682) by decide +kernel)
  have z6 := log_bounds (show logTest 33184339 125000000 (-132623572) (-132623566) by decide +kernel)
  have z7 := log_bounds (show logTest 15246839 62500000 (-141079438) (-141079432) by decide +kernel)
  have z8 := log_bounds (show logTest 287 2000 (-194142026) (-194142022) by decide +kernel)
  have z9 := log_bounds (show logTest 15246839 125000000 (-210394157) (-210394150) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept, offset, commonSlope, slopeAt, LinePlan.value, term, grad, J, Jp, V, Vp,
    LinePlan.b, q, r, ρ, LinePlan.α, A, LinePlan.μ, Arch.pole, W, f, plan, Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line1 : intercept 1 ≤ offset 1 ∧ slopeAt 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 861 100 215292430 215292433 by decide +kernel)
  have z1 := log_bounds (show logTest 161 100 47623417 47623420 by decide +kernel)
  have z2 := log_bounds (show logTest 61 100 (-49429633) (-49429631) by decide +kernel)
  have z3 := log_bounds (show logTest 39 100 (-94160855) (-94160853) by decide +kernel)
  have z4 := log_bounds (show logTest 601017 764300 (-24033719) (-24033713) by decide +kernel)
  have z5 := log_bounds (show logTest 1259339 125000000 (-459772679) (-459772672) by decide +kernel)
  have z6 := log_bounds (show logTest 57665661 125000000 (-77365191) (-77365184) by decide +kernel)
  have z7 := log_bounds (show logTest 28203161 62500000 (-79573252) (-79573246) by decide +kernel)
  have z8 := log_bounds (show logTest 2357 10000 (-144519549) (-144519545) by decide +kernel)
  have z9 := log_bounds (show logTest 28203161 125000000 (-148887971) (-148887964) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept, offset, commonSlope, slopeAt, LinePlan.value, term, grad, J, Jp, V, Vp,
    LinePlan.b, q, r, ρ, LinePlan.α, A, LinePlan.μ, Arch.pole, W, f, plan, Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line2 : intercept 2 ≤ offset 2 ∧ slopeAt 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 19 2 225129179 225129181 by decide +kernel)
  have z1 := log_bounds (show logTest 5 2 91629072 91629074 by decide +kernel)
  have z2 := log_bounds (show logTest 3 2 40546510 40546512 by decide +kernel)
  have z3 := log_bounds (show logTest 1 2 (-69314719) (-69314717) by decide +kernel)
  have z4 := log_bounds (show logTest 680227 675300 726950 726956 by decide +kernel)
  have z6 := log_bounds (show logTest 1483 5000 (-121537087) (-121537083) by decide +kernel)
  have z7 := log_bounds (show logTest 1483 10000 (-190851805) (-190851801) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept, offset, commonSlope, slopeAt, LinePlan.value, term, grad, J, Jp, V, Vp,
    LinePlan.b, q, r, ρ, LinePlan.α, A, LinePlan.μ, Arch.pole, W, f, plan, Fin.sum_univ_four] at *
  linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z6,z7]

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
    (e : Fin (316*R) ↪ Fin (316*R+2))
    (hn : 2 ≤ n) (hR : 3900 ≤ R) (hu : log n < 16348*((R:ℝ)+1))
    (h0 : m 0 = 2298*R) (h1 : m 1 = 0) (h2 : m 2 = 4624*R) (h3 : m 3 = 3078*R)
    (ht : ∀ Q : ℂ[X], Q.natDegree ≤ 2*(316*R) → ∃ i : Fin 3, ∃ y : ℝ,
      ‖((Q*P) %ₘ D).coeff (D.natDegree-1)‖ ≤
        ‖lineSample (q i) (r i) (amplitudes n i) pole m y * Q.eval (linePoint (q i) y)‖)
    (hne : ((hankel D P (316*R)).submatrix id e).det ≠ 0) :
    log ‖((hankel D P (316*R)).submatrix id e).det‖ ≤
      (34957/1000000) * ((316*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) := by
  have hm (j : Fin 4) : m j = plan.W j * R := by
    fin_cases j
    · exact h0
    · change m 1 = 0 * R
      rw [zero_mul]
      exact h1
    · exact h2
    · exact h3
  have hb := LinePlan.minor_log valid (n:=n) (R:=R) D P e hn hR hu hm ht hne
  rw [show plan.main+plan.fee = 34957 by decide, Nat.cast_ofNat] at hb
  exact hb

end Erdos699.Peaks.Eight.FourPoint.Fresh23f
