module

public import Erdos699.EightNeighborLines
public import Erdos699.EightNeighborCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Signed upper bounds for the rational minor

The normalized contribution of the change of scale is at most
−(1−μ−2/(10000·start)) log 512. The lower bound on log 512 in the budget
is rational. Thus the same signed integer bound works for every R ≥ start.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors
open Polynomial Real Finset FourPoint

set_option Elab.async false
set_option maxHeartbeats 3000000

def slopeAt (g : Frame) (p : LinePlan) (f : Fin 3 → ℝ) (i : Fin 3) :=
  Arch.grad (base g p i) (p.r i) (p.ρ i) (p.α i) p.μ (p.μ*f i)

def intercept (g : Frame) (p : LinePlan) (f : Fin 3 → ℝ) (i : Fin 3) :=
  cost g p i (p.μ*f i) - slopeAt g p f i * (p.μ*f i)

theorem support_of_tangents (g : Frame) (p : LinePlan) (f offset : Fin 3 → ℝ) (slope : ℝ)
    (shape : ∀ i, 0 < p.r i ∧ 0 < p.ρ i ∧ p.μ < p.α i ∧
      p.r i ^ 2 * p.μ * (2 * p.α i - p.μ) ≤ p.ρ i ^ 2 * 4 * (p.α i - p.μ) ^ 2 ∧
      p.μ * f i ∈ Set.Icc 0 p.μ)
    (lines : ∀ i, intercept g p f i ≤ offset i ∧ slopeAt g p f i ≤ slope)
    (total : (∑ i, offset i) + slope*p.μ ≤ p.μ * (p.main/1000000))
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = p.μ) :
    ∑ i, cost g p i (t i) ≤ p.μ * (p.main/1000000) := by
  have line (i : Fin 3) : cost g p i (t i) ≤ offset i + slope * t i := by
    have hu : t i ≤ p.μ :=
      (single_le_sum (f:=t) (fun j _ => ht j) (mem_univ i)).trans_eq hs
    obtain ⟨hr,hu',ha,hc,hf⟩ := shape i
    have hx : cost g p i (t i) ≤ cost g p i (p.μ*f i) + slopeAt g p f i * (t i-p.μ*f i) :=
      Arch.tangent (base g p i) hr hu' ha hc hf ⟨ht i,hu⟩
    obtain ⟨hi,hl⟩ := lines i
    unfold intercept at hi
    linarith only [hx,hi,mul_le_mul_of_nonneg_right hl (ht i)]
  refine (sum_le_sum (s:=univ) (fun i _ => line i)).trans ?_
  rw [sum_add_distrib, ← mul_sum, hs]
  exact total

def Budget (p : LinePlan) (A : ℤ) : Prop :=
  0 ≤ 1 - p.μ - 2 / (10000 * (p.start:ℝ)) ∧
    ((p.main+p.fee:ℕ):ℝ) / 1000000 -
      (1 - p.μ - 2 / (10000 * (p.start:ℝ))) * (6238324620/1000000000) ≤
      (A:ℝ) / 1000000

variable {g : Frame} {p : LinePlan} {A : ℤ}

private theorem budget_log (hp : Valid g p) (hA : Budget p A) {R : ℕ} (hR : p.start ≤ R)
    {x : ℝ}
    (hx : let K := ((p.K*R:ℕ):ℝ)
          let S := ((10000*R:ℕ):ℝ)
          x + K * S * log 512 ≤
            (((p.main+p.fee:ℕ):ℝ)/1000000) * K * S + K * (K+2) * log 512) :
    x ≤ (A:ℝ)/1000000 * ((p.K*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) := by
  let S := ((10000*R:ℕ):ℝ)
  let K := ((p.K*R:ℕ):ℝ)
  have hk : 0 ≤ K := Nat.cast_nonneg _
  have hs : 0 ≤ S := Nat.cast_nonneg _
  have he : S * p.μ = K := by
    unfold S K LinePlan.μ
    push_cast
    ring
  have hstart : 0 < (p.start:ℝ) := by exact_mod_cast hp.startPos
  have hr : 10000 * (p.start:ℝ) ≤ S := by
    unfold S
    exact_mod_cast Nat.mul_le_mul_left 10000 hR
  have ht : K + 2 ≤ S * (p.μ + 2 / (10000 * (p.start:ℝ))) := by
    rw [mul_add,he]
    refine add_le_add le_rfl ?_
    exact (mul_div_cancel₀ 2 (by positivity : 10000 * (p.start:ℝ) ≠ 0)).symm.le.trans
      (mul_le_mul_of_nonneg_right hr (by positivity))
  have h512 : (6238324620:ℝ)/1000000000 ≤ log 512 := by
    rw [show (512:ℝ) = 2 ^ 9 by norm_num,log_pow,Nat.cast_ofNat]
    linarith only [log_two_gt_d9]
  have hprice := (sub_le_sub_left (mul_le_mul_of_nonneg_left h512 hA.1)
    (((p.main+p.fee:ℕ):ℝ)/1000000)).trans hA.2
  have hbill := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprice hk) hs
  have herr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hk)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 512))
  change x + K*S*log 512 ≤ _ * K * S + K*(K+2)*log 512 at hx
  change x ≤ (A:ℝ)/1000000 * K * S
  linarith only [hx,hbill,herr]

theorem minor_log (hp : Valid g p) (hA : Budget p A) {n R a b : ℕ} {m : Fin 4 → ℕ}
    {c : Fin 4 → ℚ} {P : ℚ[X]} (e : Fin (p.K*R) ↪ Fin (p.K*R+2))
    (hn : 2 ≤ n) (hR : p.start ≤ R) (hu : log n < p.H*((R:ℝ)+1))
    (ha : a ≤ 7) (hb : b ≤ 7) (hc₀ : c 0 = 0)
    (hc₁ : c 1 = ((n-a:ℕ):ℚ)) (hc₂ : c 2 = ((n-b:ℕ):ℚ))
    (hm : ∀ j, m j = p.W j * R) (h₀ : 0 < m 0) (h₃ : m 3 = 0)
    (hdeg : 2*(p.K*R)+1 < ∑ i, m i)
    (hP : ∀ i, (X-C (g.point i))^(m i) ∣ P-C (c i))
    (hne : ((hankel (denominator g.point m) P (p.K*R)).submatrix id e).det ≠ 0) :
    log |(((hankel (denominator g.point m) P (p.K*R)).submatrix id e).det:ℝ)| ≤
      (A:ℝ)/1000000 * ((p.K*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) := by
  have hq (i : Fin 3) (j : Fin 4) : 512*p.q i ≠ (realPole g) j := by
    intro hh
    have he : p.q i = (scaledPole g) j := mul_left_cancel₀ (by norm_num : (512:ℝ) ≠ 0) hh
    have hd := hp.poleGap i j
    rw [he,sub_self,abs_zero] at hd
    exact (hp.rPos i).not_ge hd
  have ht := sample (f:=g) (q:=fun i => 512*p.q i) (r:=fun i => 512*p.r i)
    hn ha hb hc₀ hc₁ hc₂ ⟨mul_pos (by norm_num) (hp.qPos 0),hp.gap₀⟩ hp.gap₁
    (fun i => mul_pos (by norm_num) (hp.rPos i)) hq h₀ h₃ hdeg hP
  let D := denominator (fun i => ((realPole g) i:ℂ)) m
  have hd : ((hankel D (P.map (Rat.castHom ℂ)) (p.K*R)).submatrix id e).det ≠ 0 := by
    unfold D
    rw [complex_minor]
    exact_mod_cast hne
  have hh := scaled_log hp D (P.map (Rat.castHom ℂ)) e hn hR hu hm ht hd
  unfold D at hh
  rw [complex_minor,Complex.norm_ratCast] at hh
  exact budget_log hp hA hR hh

theorem arch_of_valid (hp : Valid g p) (hA : Budget p A)
    (hk₀ : p.K < p.W 0) (hk₂ : p.K < p.W 2) (hz : p.W 3 = 0) :
    ArchBound g (p.W 0) (p.W 1) (p.W 2) p.K p.H p.start A := by
  intro n R a b m c P e hn hR hu ha hb hc₀ hc₁ hc₂ h₀ h₁ h₂ h₃ hP hne
  have hr := hp.startPos.trans_le hR
  have h0 : p.K*R < m 0 := (Nat.mul_lt_mul_of_pos_right hk₀ hr).trans_eq h₀.symm
  have h2 : p.K*R < m 2 := (Nat.mul_lt_mul_of_pos_right hk₂ hr).trans_eq h₂.symm
  have hm (i : Fin 4) : m i = p.W i * R := by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · simp [h₃,hz]
  have hdeg : 2*(p.K*R)+1 < ∑ i, m i := by
    rw [Fin.sum_univ_four]
    omega
  exact minor_log hp hA e hn hR hu ha hb hc₀ hc₁ hc₂ hm (Nat.zero_lt_of_lt h0) h₃ hdeg hP hne

end Erdos699.Peaks.Eight.Hk.Neighbors
