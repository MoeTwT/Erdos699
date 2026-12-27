module

public import Erdos699.EightFreshArchParams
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
namespace Erdos699.Peaks.Eight.FourPoint.FreshArch
open Real Set Finset
open Arch (term grad Jp Vp log_bounds logTest tangent)

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def value (i : Fin 3) (t : ℝ) := term (b i) (r i) (ρ i) (α i) μ t
def slopeAt (i : Fin 3) := grad (b i) (r i) (ρ i) (α i) μ (μ*f i)
def intercept (i : Fin 3) := value i (μ*f i) - slopeAt i * (μ*f i)
def commonSlope : ℝ := -315328/1000000
def offset : Fin 3 → ℝ := ![86057/100000000, 19080/100000000, 3555/100000000]

private theorem line0 : intercept 0 ≤ offset 0 ∧ slopeAt 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 19699 10000 67798273 67798284 by decide +kernel)
  have z1 := log_bounds (show logTest 50301 10000 161543981 161543992 by decide +kernel)
  have z2 := log_bounds (show logTest 60301 10000 179676354 179676365 by decide +kernel)
  have z3 := log_bounds (show logTest 70301 10000 195020088 195020099 by decide +kernel)
  have z4 := log_bounds (show logTest 301247793 9557500 345060692 345060703 by decide +kernel)
  have z5 := log_bounds (show logTest 2771 200000 (-427910916) (-427910905) by decide +kernel)
  have z6 := log_bounds (show logTest 54149 200000 (-130657792) (-130657781) by decide +kernel)
  have z7 := log_bounds (show logTest 25689 100000 (-135910736) (-135910725) by decide +kernel)
  have z8 := log_bounds (show logTest 1423 10000 (-194981783) (-194981772) by decide +kernel)
  have z9 := log_bounds (show logTest 25689 200000 (-205225454) (-205225443) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept, offset, commonSlope, slopeAt, value, term, grad, J, Jp, V, Vp,
    b, q, r, ρ, α, A, h, μ, pole, w, f, Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line1 : intercept 1 ≤ offset 1 ∧ slopeAt 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 37181 5000 200635991 200636002 by decide +kernel)
  have z1 := log_bounds (show logTest 2181 5000 (-82965448) (-82965437) by decide +kernel)
  have z2 := log_bounds (show logTest 2819 5000 (-57305576) (-57305565) by decide +kernel)
  have z3 := log_bounds (show logTest 7819 5000 44711870 44711881 by decide +kernel)
  have z4 := log_bounds (show logTest 69658883 73480000 (-5340309) (-5340298) by decide +kernel)
  have z5 := log_bounds (show logTest 809 100000 (-481712660) (-481712649) by decide +kernel)
  have z6 := log_bounds (show logTest 36171 100000 (-101691255) (-101691244) by decide +kernel)
  have z7 := log_bounds (show logTest 17681 50000 (-103953244) (-103953233) by decide +kernel)
  have z8 := log_bounds (show logTest 1849 10000 (-168794020) (-168794009) by decide +kernel)
  have z9 := log_bounds (show logTest 17681 100000 (-173267962) (-173267951) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept, offset, commonSlope, slopeAt, value, term, grad, J, Jp, V, Vp,
    b, q, r, ρ, α, A, h, μ, pole, w, f, Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9]

private theorem line2 : intercept 2 ≤ offset 2 ∧ slopeAt 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 85831 10000 214979510 214979521 by decide +kernel)
  have z1 := log_bounds (show logTest 15831 10000 45938490 45938501 by decide +kernel)
  have z2 := log_bounds (show logTest 5831 10000 (-53939664) (-53939653) by decide +kernel)
  have z3 := log_bounds (show logTest 4169 10000 (-87490895) (-87490884) by decide +kernel)
  have z4 := log_bounds (show logTest 63205659 45552500 32752828 32752839 by decide +kernel)
  have z5 := log_bounds (show logTest 611 200000 (-579097574) (-579097563) by decide +kernel)
  have z6 := log_bounds (show logTest 68509 200000 (-107135230) (-107135219) by decide +kernel)
  have z7 := log_bounds (show logTest 33949 100000 (-108031084) (-108031073) by decide +kernel)
  have z8 := log_bounds (show logTest 108 625 (-175562048) (-175562037) by decide +kernel)
  have z9 := log_bounds (show logTest 33949 200000 (-177345802) (-177345791) by decide +kernel)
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
    ∑ i, value i (t i) ≤ μ * (-271840/1000000) := by
  have hu (i : Fin 3) : t i ≤ μ :=
    (single_le_sum (f:=t) (fun j _ => ht j) (mem_univ i)).trans_eq hs
  refine (sum_le_sum (s:=univ) (fun i _ => line_bound i ⟨ht i,hu i⟩)).trans ?_
  rw [sum_add_distrib, ← mul_sum, hs]
  norm_num [Fin.sum_univ_three,offset,commonSlope,μ]

end Erdos699.Peaks.Eight.FourPoint.FreshArch
