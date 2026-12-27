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
namespace Erdos699.Peaks.Eight.FourPoint.Fresh23e
open Polynomial Real Set Finset
open Arch (term grad Jp Vp log_bounds logTest tangent)
open Erdos699.Peaks.Eight.Hk (amplitudes)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def pole : Fin 4 → ℝ := Arch.pole
def q : Fin 3 → ℝ := ![17989/10000, 21379/2500, 19/2]
def r : Fin 3 → ℝ := ![17989/10000, 1121/2500, 1/2]
def s : Fin 3 → ℝ := ![62011/10000, 1379/2500, 1/2]
def ρ : Fin 3 → ℝ := ![5200321797/94840000, 160106517/192527500, 182593081/168817500]
def A : Fin 3 → ℕ := ![1342, 2839, 1499]
def W : Fin 4 → ℕ := ![2195, 0, 4221, 3584]
def f : Fin 3 → ℝ := ![52991/100000, 47009/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,530,15989,3900,23444,413⟩

theorem line_r_pos (i : Fin 3) : 0 < r i := by
  fin_cases i <;> norm_num [r]

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) pole W (A i) 530 := by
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
def commonSlope : ℝ := -741474/10000000
def offset : Fin 3 → ℝ := ![3691642/1000000000, 1480621/1000000000, 0]

private theorem line0 : intercept 0 ≤ offset 0 ∧ slopeAt 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 17989 10000 58717535 58717539 by decide +kernel)
  have z1 := log_bounds (show logTest 52011 10000 164887012 164887016 by decide +kernel)
  have z2 := log_bounds (show logTest 62011 10000 182472667 182472672 by decide +kernel)
  have z3 := log_bounds (show logTest 72011 10000 197423377 197423381 by decide +kernel)
  have z4 := log_bounds (show logTest 5200321797 94840000 400428449 400428456 by decide +kernel)
  have z5 := log_bounds (show logTest 2808523 100000000 (-357251150) (-357251143) by decide +kernel)
  have z6 := log_bounds (show logTest 24031477 100000000 (-142580571) (-142580564) by decide +kernel)
  have z7 := log_bounds (show logTest 10611477 50000000 (-155008689) (-155008682) by decide +kernel)
  have z8 := log_bounds (show logTest 671 5000 (-200842407) (-200842404) by decide +kernel)
  have z9 := log_bounds (show logTest 10611477 100000000 (-224323407) (-224323400) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept, offset, commonSlope, slopeAt, LinePlan.value, term, grad, J, Jp, V, Vp,
    LinePlan.b, q, r, ρ, LinePlan.α, A, LinePlan.μ, Arch.pole, W, f, plan, Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line1 : intercept 1 ≤ offset 1 ∧ slopeAt 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 21379 2500 214611838 214611842 by decide +kernel)
  have z1 := log_bounds (show logTest 3879 2500 43928664 43928668 by decide +kernel)
  have z2 := log_bounds (show logTest 1379 2500 (-59493215) (-59493211) by decide +kernel)
  have z3 := log_bounds (show logTest 1121 2500 (-80206961) (-80206957) by decide +kernel)
  have z4 := log_bounds (show logTest 160106517 192527500 (-18439971) (-18439964) by decide +kernel)
  have z5 := log_bounds (show logTest 2491477 100000000 (-369229451) (-369229445) by decide +kernel)
  have z6 := log_bounds (show logTest 54288523 100000000 (-61085738) (-61085731) by decide +kernel)
  have z7 := log_bounds (show logTest 25898523 50000000 (-65783710) (-65783703) by decide +kernel)
  have z8 := log_bounds (show logTest 2839 10000 (-125913323) (-125913319) by decide +kernel)
  have z9 := log_bounds (show logTest 25898523 100000000 (-135098428) (-135098421) by decide +kernel)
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
  have z4 := log_bounds (show logTest 182593081 168817500 7844179 7844186 by decide +kernel)
  have z6 := log_bounds (show logTest 1499 5000 (-120463971) (-120463967) by decide +kernel)
  have z7 := log_bounds (show logTest 1499 10000 (-189778689) (-189778685) by decide +kernel)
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
    (e : Fin (530*R) ↪ Fin (530*R+2))
    (hn : 2 ≤ n) (hR : 3900 ≤ R) (hu : log n < 15989*((R:ℝ)+1))
    (h0 : m 0 = 2195*R) (h1 : m 1 = 0) (h2 : m 2 = 4221*R) (h3 : m 3 = 3584*R)
    (ht : ∀ Q : ℂ[X], Q.natDegree ≤ 2*(530*R) → ∃ i : Fin 3, ∃ y : ℝ,
      ‖((Q*P) %ₘ D).coeff (D.natDegree-1)‖ ≤
        ‖lineSample (q i) (r i) (amplitudes n i) pole m y * Q.eval (linePoint (q i) y)‖)
    (hne : ((hankel D P (530*R)).submatrix id e).det ≠ 0) :
    log ‖((hankel D P (530*R)).submatrix id e).det‖ ≤
      (23857/1000000) * ((530*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) := by
  have hm (j : Fin 4) : m j = plan.W j * R := by
    fin_cases j
    · exact h0
    · change m 1 = 0 * R
      rw [zero_mul]
      exact h1
    · exact h2
    · exact h3
  have hb := LinePlan.minor_log valid (n:=n) (R:=R) D P e hn hR hu hm ht hne
  rw [show plan.main+plan.fee = 23857 by decide, Nat.cast_ofNat] at hb
  exact hb

end Erdos699.Peaks.Eight.FourPoint.Fresh23e
