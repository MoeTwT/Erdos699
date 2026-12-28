module

public import Erdos699.EightFreshLines
public import Erdos699.EightHkPairCut
import Mathlib.Tactic.Linarith

/-!
# Tangent certificates for the remaining pairs at 0413

Use the active poles 0,8,9 or 0,7,8. The extra pole has order zero.
The line plan may start earlier than the rank estimate.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded
open Polynomial Real Finset FourPoint

set_option maxHeartbeats 2200000
set_option Elab.async false

def pairSlope (p : LinePlan) (f : Fin 3 → ℝ) (i : Fin 3) :=
  Arch.grad (p.b i) (p.r i) (p.ρ i) (p.α i) p.μ (p.μ*f i)

def pairIntercept (p : LinePlan) (f : Fin 3 → ℝ) (i : Fin 3) :=
  p.value i (p.μ*f i) - pairSlope p f i * (p.μ*f i)

theorem pairSupport (p : LinePlan) (f offset : Fin 3 → ℝ) (slope : ℝ)
    (shape : ∀ i, 0 < p.r i ∧ 0 < p.ρ i ∧ p.μ < p.α i ∧
      p.r i ^ 2 * p.μ * (2 * p.α i - p.μ) ≤ p.ρ i ^ 2 * 4 * (p.α i - p.μ) ^ 2 ∧
      p.μ * f i ∈ Set.Icc 0 p.μ)
    (lines : ∀ i, pairIntercept p f i ≤ offset i ∧ pairSlope p f i ≤ slope)
    (total : (∑ i, offset i) + slope*p.μ ≤ p.μ * (p.main/1000000))
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = p.μ) :
    ∑ i, p.value i (t i) ≤ p.μ * (p.main/1000000) := by
  have line (i : Fin 3) : p.value i (t i) ≤ offset i + slope * t i := by
    have hu : t i ≤ p.μ :=
      (single_le_sum (f:=t) (fun j _ => ht j) (mem_univ i)).trans_eq hs
    obtain ⟨hr,hu',ha,hc,hf⟩ := shape i
    have hx : p.value i (t i) ≤ p.value i (p.μ*f i) + pairSlope p f i * (t i-p.μ*f i) :=
      Arch.tangent (p.b i) hr hu' ha hc hf ⟨ht i,hu⟩
    obtain ⟨hi,hl⟩ := lines i
    unfold pairIntercept at hi
    linarith only [hx,hi,mul_le_mul_of_nonneg_right hl (ht i)]
  refine (sum_le_sum (s:=univ) (fun i _ => line i)).trans ?_
  rw [sum_add_distrib, ← mul_sum, hs]
  exact total

theorem pairArch (p : LinePlan) (hp : p.Valid) {start : ℕ} (hs : p.start ≤ start) :
    Pair.ArchBound (p.W 0) (p.W 1) (p.W 2) (p.W 3) p.K p.H start (p.main+p.fee) p.q p.r := by
  intro n R hn hR hu D P e ht he
  let m : Fin 4 → ℕ := ![p.W 0*R,p.W 1*R,p.W 2*R,p.W 3*R]
  have hm (j : Fin 4) : m j = p.W j * R := by fin_cases j <;> rfl
  exact LinePlan.minor_log hp D P e hn (hs.trans hR) hu hm ht he

end Erdos699.Peaks.Eight.Hk.Next25.Rounded
