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
namespace Erdos699.Peaks.Eight.FourPoint.Fresh27d
open Polynomial Real Set Finset
open Arch (term grad Jp Vp log_bounds logTest tangent)
open Erdos699.Peaks.Eight.Hk (amplitudes)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def pole : Fin 4 → ℝ := Arch.pole
def q : Fin 3 → ℝ := ![3249/2000, 74829/10000, 17/2]
def r : Fin 3 → ℝ := ![3249/2000, 4829/10000, 1/2]
def s : Fin 3 → ℝ := ![10751/2000, 4829/10000, 1/2]
def ρ : Fin 3 → ℝ := ![100698573/2542750, 74482233/85943750, 139861421/117168000]
def A : Fin 3 → ℕ := ![1368, 3135, 1758]
def W : Fin 4 → ℕ := ![2225, 3686, 4089, 0]
def f : Fin 3 → ℝ := ![53853/100000, 46147/100000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,495,15172,4400,49653,347⟩

theorem line_r_pos (i : Fin 3) : 0 < r i := by
  fin_cases i <;> norm_num [r]

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) pole W (A i) 495 := by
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
def commonSlope : ℝ := -408290/10000000
def offset : Fin 3 → ℝ := ![3198593/1000000000, 1280162/1000000000, 0]

private theorem line0 : intercept 0 ≤ offset 0 ∧ slopeAt 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 3249 2000 48520006 48520010 by decide +kernel)
  have z1 := log_bounds (show logTest 10751 2000 168185157 168185161 by decide +kernel)
  have z2 := log_bounds (show logTest 12751 2000 185246250 185246254 by decide +kernel)
  have z3 := log_bounds (show logTest 14751 2000 199816368 199816372 by decide +kernel)
  have z4 := log_bounds (show logTest 100698573 2542750 367888543 367888549 by decide +kernel)
  have z5 := log_bounds (show logTest 5331447 200000000 (-362469471) (-362469465) by decide +kernel)
  have z6 := log_bounds (show logTest 49388553 200000000 (-139859872) (-139859865) by decide +kernel)
  have z7 := log_bounds (show logTest 22028553 100000000 (-151283074) (-151283068) by decide +kernel)
  have z8 := log_bounds (show logTest 171 1250 (-198923529) (-198923526) by decide +kernel)
  have z9 := log_bounds (show logTest 22028553 200000000 (-220597792) (-220597786) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept, offset, commonSlope, slopeAt, LinePlan.value, term, grad, J, Jp, V, Vp,
    LinePlan.b, q, r, ρ, LinePlan.α, A, LinePlan.μ, Arch.pole, W, f, plan, Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line1 : intercept 1 ≤ offset 1 ∧ slopeAt 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 74829 10000 201262040 201262044 by decide +kernel)
  have z1 := log_bounds (show logTest 4829 10000 (-72794570) (-72794566) by decide +kernel)
  have z2 := log_bounds (show logTest 5171 10000 (-65951902) (-65951898) by decide +kernel)
  have z3 := log_bounds (show logTest 15171 10000 41680060 41680064 by decide +kernel)
  have z4 := log_bounds (show logTest 74482233 85943750 (-14313243) (-14313237) by decide +kernel)
  have z5 := log_bounds (show logTest 4568553 200000000 (-377912087) (-377912081) by decide +kernel)
  have z6 := log_bounds (show logTest 120831447 200000000 (-50392083) (-50392076) by decide +kernel)
  have z7 := log_bounds (show logTest 58131447 100000000 (-54246344) (-54246338) by decide +kernel)
  have z8 := log_bounds (show logTest 627 2000 (-115995594) (-115995590) by decide +kernel)
  have z9 := log_bounds (show logTest 58131447 200000000 (-123561063) (-123561056) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept, offset, commonSlope, slopeAt, LinePlan.value, term, grad, J, Jp, V, Vp,
    LinePlan.b, q, r, ρ, LinePlan.α, A, LinePlan.μ, Arch.pole, W, f, plan, Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line2 : intercept 2 ≤ offset 2 ∧ slopeAt 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 17 2 214006615 214006617 by decide +kernel)
  have z1 := log_bounds (show logTest 3 2 40546510 40546512 by decide +kernel)
  have z2 := log_bounds (show logTest 1 2 (-69314719) (-69314717) by decide +kernel)
  have z3 := log_bounds (show logTest 139861421 117168000 17704325 17704332 by decide +kernel)
  have z5 := log_bounds (show logTest 879 2500 (-104526113) (-104526109) by decide +kernel)
  have z6 := log_bounds (show logTest 879 5000 (-173840831) (-173840827) by decide +kernel)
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
    (e : Fin (495*R) ↪ Fin (495*R+2))
    (hn : 2 ≤ n) (hR : 4400 ≤ R) (hu : log n < 15172*((R:ℝ)+1))
    (h0 : m 0 = 2225*R) (h1 : m 1 = 3686*R) (h2 : m 2 = 4089*R) (h3 : m 3 = 0)
    (ht : ∀ Q : ℂ[X], Q.natDegree ≤ 2*(495*R) → ∃ i : Fin 3, ∃ y : ℝ,
      ‖((Q*P) %ₘ D).coeff (D.natDegree-1)‖ ≤
        ‖lineSample (q i) (r i) (amplitudes n i) pole m y * Q.eval (linePoint (q i) y)‖)
    (hne : ((hankel D P (495*R)).submatrix id e).det ≠ 0) :
    log ‖((hankel D P (495*R)).submatrix id e).det‖ ≤
      (50000/1000000) * ((495*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) := by
  have hm (j : Fin 4) : m j = plan.W j * R := by
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · change m 3 = 0 * R
      rw [zero_mul]
      exact h3
  have hb := LinePlan.minor_log valid (n:=n) (R:=R) D P e hn hR hu hm ht hne
  rw [show plan.main+plan.fee = 50000 by decide, Nat.cast_ofNat] at hb
  exact hb

end Erdos699.Peaks.Eight.FourPoint.Fresh27d
