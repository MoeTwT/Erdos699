module

public import Erdos699.EightFourArchParams
public import Erdos699.EightFourArchTangent
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Simultaneous upper bound on the three vertical lines

All three supporting lines use a common upper bound on their slopes.
Summing them needs only nonnegative coordinates with the prescribed sum.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Arch
open Real Set Finset

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def value (i : Fin 3) (t : ℝ) := term (b i) (r i) (ρ i) (α i) μ t
def slopeAt (i : Fin 3) := grad (b i) (r i) (ρ i) (α i) μ (μ*f i)
def intercept (i : Fin 3) := value i (μ*f i) - slopeAt i * (μ*f i)
def commonSlope : ℝ := -338499/1000000
def offset : Fin 3 → ℝ := ![203834/100000000, 40572/100000000, 23745/100000000]

private theorem line0 : intercept 0 ≤ offset 0 ∧ slopeAt 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 159 80 68687751 68687762 by decide +kernel)
  have z1 := log_bounds (show logTest 401 80 161193474 161193485 by decide +kernel)
  have z2 := log_bounds (show logTest 481 80 179384058 179384069 by decide +kernel)
  have z3 := log_bounds (show logTest 561 80 194769422 194769433 by decide +kernel)
  have z4 := log_bounds (show logTest 179575283 5926500 341116065 341116076 by decide +kernel)
  have z5 := log_bounds (show logTest 139563 6250000 (-380182069) (-380182058) by decide +kernel)
  have z6 := log_bounds (show logTest 1430437 6250000 (-147460153) (-147460142) by decide +kernel)
  have z7 := log_bounds (show logTest 645437 3125000 (-157726201) (-157726190) by decide +kernel)
  have z8 := log_bounds (show logTest 157 1250 (-207465308) (-207465297) by decide +kernel)
  have z9 := log_bounds (show logTest 645437 6250000 (-227040919) (-227040908) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept, offset, commonSlope, slopeAt, value, term, grad, J, Jp, V, Vp,
    b, q, r, ρ, α, A, h, μ, pole, w, f, Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line1 : intercept 1 ≤ offset 1 ∧ slopeAt 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 7417 1000 200377461 200377472 by decide +kernel)
  have z1 := log_bounds (show logTest 417 1000 (-87466911) (-87466900) by decide +kernel)
  have z2 := log_bounds (show logTest 583 1000 (-53956815) (-53956804) by decide +kernel)
  have z3 := log_bounds (show logTest 1583 1000 45932173 45932184 by decide +kernel)
  have z4 := log_bounds (show logTest 128711727 132296000 (-2746666) (-2746655) by decide +kernel)
  have z5 := log_bounds (show logTest 77193 6250000 (-439402802) (-439402791) by decide +kernel)
  have z6 := log_bounds (show logTest 1832807 6250000 (-122673285) (-122673274) by decide +kernel)
  have z7 := log_bounds (show logTest 877807 3125000 (-126976287) (-126976276) by decide +kernel)
  have z8 := log_bounds (show logTest 191 1250 (-187862546) (-187862535) by decide +kernel)
  have z9 := log_bounds (show logTest 877807 6250000 (-196291005) (-196290994) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept, offset, commonSlope, slopeAt, value, term, grad, J, Jp, V, Vp,
    b, q, r, ρ, α, A, h, μ, pole, w, f, Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line2 : intercept 2 ≤ offset 2 ∧ slopeAt 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 86023 10000 215202955 215202966 by decide +kernel)
  have z1 := log_bounds (show logTest 16023 10000 47144004 47144015 by decide +kernel)
  have z2 := log_bounds (show logTest 6023 10000 (-50699967) (-50699956) by decide +kernel)
  have z3 := log_bounds (show logTest 3977 10000 (-92205738) (-92205727) by decide +kernel)
  have z4 := log_bounds (show logTest 196013061 135737500 36745837 36745848 by decide +kernel)
  have z5 := log_bounds (show logTest 13311 1562500 (-476545168) (-476545157) by decide +kernel)
  have z6 := log_bounds (show logTest 109641 390625 (-127053668) (-127053657) by decide +kernel)
  have z7 := log_bounds (show logTest 425253 1562500 (-130135815) (-130135804) by decide +kernel)
  have z8 := log_bounds (show logTest 723 5000 (-193378402) (-193378391) by decide +kernel)
  have z9 := log_bounds (show logTest 425253 3125000 (-199450533) (-199450522) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept, offset, commonSlope, slopeAt, value, term, grad, J, Jp, V, Vp,
    b, q, r, ρ, α, A, h, μ, pole, w, f, Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem lines (i : Fin 3) : intercept i ≤ offset i ∧ slopeAt i ≤ commonSlope := by
  fin_cases i
  · exact line0
  · exact line1
  · exact line2

private theorem shape (i : Fin 3) :
    0 < r i ∧ 0 < ρ i ∧ μ < α i ∧
      r i ^ 2 * μ * (2 * α i - μ) ≤ ρ i ^ 2 * 4 * (α i - μ) ^ 2 ∧
      μ * f i ∈ Icc 0 μ := by
  fin_cases i <;> norm_num [r, ρ, α, μ, A, f, Set.mem_Icc]

theorem line_bound (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 μ) :
    value i t ≤ offset i + commonSlope*t := by
  obtain ⟨hr,hu,ha,hc,hf⟩ := shape i
  have hs : value i t ≤ value i (μ*f i) + slopeAt i * (t-μ*f i) :=
    tangent (b i) hr hu ha hc hf ht
  obtain ⟨hi,hl⟩ := lines i
  unfold intercept at hi
  linarith only [hs,hi,mul_le_mul_of_nonneg_right hl ht.1]

theorem support (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = μ) :
    ∑ i, value i (t i) ≤ μ * (-276420/1000000) := by
  have hu (i : Fin 3) : t i ≤ μ :=
    (single_le_sum (f:=t) (fun j _ => ht j) (mem_univ i)).trans_eq hs
  refine (sum_le_sum (s:=univ) (fun i _ => line_bound i ⟨ht i,hu i⟩)).trans ?_
  rw [sum_add_distrib, ← mul_sum, hs]
  norm_num [Fin.sum_univ_three,offset,commonSlope,μ]

end Erdos699.Peaks.Eight.FourPoint.Arch
