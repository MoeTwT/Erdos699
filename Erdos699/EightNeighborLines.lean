module

public import Erdos699.EightFreshLines
public import Erdos699.EightNeighborSample
public import Erdos699.EightNeighborScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The logarithmic cost of the sampled minor

A line plan is written in coordinates divided by 512. The loss from
the column degrees is retained explicitly, so the final bound can be
negative. All three group sizes may vary, including empty groups.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors
open Polynomial Real Finset FourPoint

set_option Elab.async false
set_option maxHeartbeats 3000000

def base (f : Frame) (p : LinePlan) (i : Fin 3) : ℝ :=
  (if i = 0 then (p.H:ℝ)/10000 else 0) -
    ∑ j, ((p.W j:ℝ)/10000) * log |p.q i - (scaledPole f) j|
def cost (f : Frame) (p : LinePlan) (i : Fin 3) (t : ℝ) :=
  Arch.term (base f p i) (p.r i) (p.ρ i) (p.α i) p.μ t

structure Valid (f : Frame) (p : LinePlan) : Prop where
  inj : Function.Injective p.q
  rhoEq : ∀ i j, i ≠ j → (p.q j - p.q i)^2 = p.ρ i * p.ρ j
  rhoPos : ∀ i, 0 < p.ρ i
  qPos : ∀ i, 0 < p.q i
  rPos : ∀ i, 0 < p.r i
  sPos : ∀ i, 0 < p.s i
  absBound : ∀ i, (1+p.q i)^2 + (p.s i)^2 ≤ 121
  gap : ∀ i j, i ≠ j → (p.s i)^2 + (p.s j)^2 ≤ (p.q i - p.q j)^2
  poleGap : ∀ i j, p.r i ≤ |p.q i - (scaledPole f) j|
  decay : ∀ i, Reserve.Available (p.q i) (p.r i) (p.s i) (scaledPole f) p.W (p.A i) p.K
  order : ∀ i, p.K ≤ p.A i
  upper : ∀ i, p.A i ≤ 10000
  kPos : 0 < p.K
  startPos : 0 < p.start
  height : 7 ≤ p.H
  feePos : 1 ≤ p.fee
  overhead : 100 * (p.H + 51) + p.start ≤ p.fee * p.start
  weights : ∑ j, p.W j = 10000
  gap₀ : 512*p.q 0 < realPole f 1
  gap₁ : realPole f 1 < 512*p.q 1 ∧ 512*p.q 1 < realPole f 2
  support : ∀ t : Fin 3 → ℝ, (∀ i, 0 ≤ t i) → ∑ i, t i = p.μ →
    ∑ i, cost f p i (t i) ≤ p.μ * (p.main / 1000000)

variable {f : Frame} {p : LinePlan}

private theorem overhead (hp : Valid f p) {R : ℕ} (hR : p.start ≤ R) :
    let S := ((10000*R:ℕ):ℝ)
    log 2 + log 121 + log 6 + p.H + 13/6 + 2*log S ≤ S*(p.fee/1000000) := by
  intro S
  have hS : 0 < S := by
    have hr := hp.startPos.trans_le hR
    unfold S
    positivity
  have hx := log_le_sub_one_of_pos (show 0 < S/50000000 by positivity)
  rw [log_div hS.ne' (by norm_num)] at hx
  have ha := log_le_log (by norm_num : (0:ℝ)<50000000) (by norm_num : (50000000:ℝ) ≤ 2^26)
  have hb := log_le_log (by norm_num : (0:ℝ)<121) (by norm_num : (121:ℝ) ≤ 2^7)
  have hc := log_le_log (by norm_num : (0:ℝ)<6) (by norm_num : (6:ℝ) ≤ 2^3)
  rw [log_pow, Nat.cast_ofNat] at ha hb hc
  have hfee : 100*((p.H:ℝ)+51)+p.start ≤ (p.fee:ℝ)*p.start := by exact_mod_cast hp.overhead
  have hmul := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α:=ℝ) |>.mpr hR)
    (sub_nonneg.mpr (show (1:ℝ) ≤ p.fee by exact_mod_cast hp.feePos))
  have hss : S = 10000*(R:ℝ) := by simp only [S,Nat.cast_mul,Nat.cast_ofNat]
  have hsfee : S*(p.fee/1000000) = (R:ℝ)*p.fee/100 := by rw [hss]; ring
  rw [hsfee]
  linarith only [hS,hss,hx,ha,hb,hc,log_two_lt_d9,hfee,hmul]

private theorem amplitude_log (hp : Valid f p) {n R : ℕ}
    (hu : log n < p.H*((R:ℝ)+1)) (i : Fin 3) :
    log (amplitudes n i) ≤ (if i=0 then p.H*(R:ℝ) else 0) + p.H := by
  have h7 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7)
  have hH : (7:ℝ) ≤ p.H := by exact_mod_cast hp.height
  fin_cases i
  · change log (n:ℝ) ≤ p.H*(R:ℝ)+p.H
    linarith only [hu]
  · change log 7 ≤ 0+(p.H:ℝ)
    linarith only [h7,hH]
  · change log 7 ≤ 0+(p.H:ℝ)
    linarith only [h7,hH]

private theorem size_mu (p : LinePlan) (R : ℕ) : ((10000*R:ℕ):ℝ)*p.μ = ((p.K*R:ℕ):ℝ) := by
  unfold LinePlan.μ
  push_cast
  ring

private theorem scale_rate {R : ℕ} (p : LinePlan) (i : Fin 3) :
    ((10000*R:ℕ):ℝ)*base f p i =
      (if i=0 then p.H*(R:ℝ) else 0) - poleRate (p.q i) (scaledPole f) (fun j => p.W j * R) := by
  rw [base, mul_sub, mul_sum, poleRate]
  congr 1
  · split
    · push_cast
      ring
    · exact mul_zero _
  · exact sum_congr rfl fun j _ => by push_cast; ring

private theorem scale_term {S : ℝ} (hs : 0 < S) (B T U a M x : ℝ) :
    S^2 * Arch.term B T U a M (x/S) =
      x*(S*B) + x*(S*M-x)*log U + S^2*J (x/S) T a := by
  unfold Arch.term
  field_simp

private theorem one_line (hp : Valid f p) {n R : ℕ} (hn : 2 ≤ n) (hR : p.start ≤ R)
    (hu : log n < p.H*((R:ℝ)+1)) (i : Fin 3) {l : ℕ} (hl : l ≤ p.K*R) :
    log ((6*amplitudes n i)^l *
      groupCost (p.q i) (p.r i) (p.ρ i) (scaledPole f) (fun j => p.W j * R) (p.K*R) l (p.L R i)) ≤
      ((10000*R:ℕ):ℝ)^2 * cost f p i ((l:ℝ)/((10000*R:ℕ):ℝ)) +
      (l:ℝ) * (log 6 + p.H + 13/6 + 2*log ((10000*R:ℕ):ℝ)) := by
  have hr := hp.startPos.trans_le hR
  have hs : 0 < ((10000*R:ℕ):ℝ) := by positivity
  have hc := amplitudes_pos hn i
  have hv := groupCost_log (q:=p.q i) (t:=(scaledPole f)) (m:=fun j => p.W j*R) hc
    (hp.rPos i) (hp.rhoPos i) (by positivity : 0 < 10000*R) hl
    (hl.trans (Nat.mul_le_mul_right R (hp.order i))) (Nat.mul_le_mul_right R (hp.upper i))
  have hs' : ((p.A i * R:ℕ):ℝ)/((10000*R:ℕ):ℝ) = p.α i := by
    unfold LinePlan.α
    push_cast
    exact mul_div_mul_right _ _ (by positivity : (R:ℝ) ≠ 0)
  rw [hs', log_mul (by norm_num) hc.ne'] at hv
  refine hv.trans ?_
  rw [cost,scale_term hs, size_mu, scale_rate (f:=f)]
  have ha := mul_le_mul_of_nonneg_left (amplitude_log hp hu i) (Nat.cast_nonneg (α:=ℝ) l)
  linarith only [ha]

private theorem combined (hp : Valid f p) {n R : ℕ} {l : Fin 3 → ℕ}
    (hn : 2 ≤ n) (hR : p.start ≤ R) (hu : log n < p.H*((R:ℝ)+1)) (hl : ∑ i, l i = p.K*R) :
    let Z := ∏ i, (6 * amplitudes n i) ^ l i *
      groupCost (p.q i) (p.r i) (p.ρ i) (scaledPole f) (fun j => p.W j * R) (p.K*R) (l i) (p.L R i)
    0 < Z ∧ log Z ≤ ((p.K*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) * (p.main/1000000) +
      ((p.K*R:ℕ):ℝ) * (log 6 + p.H + 13/6 + 2*log ((10000*R:ℕ):ℝ)) := by
  have hr := hp.startPos.trans_le hR
  have hpos (i : Fin 3) : 0 < (6 * amplitudes n i) ^ l i *
      groupCost (p.q i) (p.r i) (p.ρ i) (scaledPole f) (fun j => p.W j * R) (p.K*R) (l i) (p.L R i) :=
    mul_pos (pow_pos (mul_pos (by norm_num) (amplitudes_pos hn i)) _)
      (groupCost_positive (hp.rPos i) (hp.rhoPos i) _ _ _ _ _ _)
  have hc (i : Fin 3) : l i ≤ p.K*R :=
    (single_le_sum (f:=l) (fun j _ => Nat.zero_le (l j)) (mem_univ i)).trans_eq hl
  refine ⟨prod_pos (fun i _ => hpos i),?_⟩
  rw [log_prod (fun i _ => (hpos i).ne')]
  have hb := sum_le_sum (s:=univ) fun i _ => one_line hp hn hR hu i (hc i)
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← Nat.cast_sum, hl] at hb
  refine hb.trans (add_le_add ?_ le_rfl)
  have hs := hp.support (fun i => (l i:ℝ)/((10000*R:ℕ):ℝ)) (fun _ => by positivity) (by
    rw [← sum_div, ← Nat.cast_sum, hl, ← size_mu]
    exact mul_div_cancel_left₀ _ (by positivity))
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg ((10000*R:ℕ):ℝ))).trans (le_of_eq ?_)
  rw [← size_mu p R]
  ring

theorem scaled_log (hp : Valid f p) {n R : ℕ} {m : Fin 4 → ℕ} (D P : ℂ[X])
    (e : Fin (p.K*R) ↪ Fin (p.K*R+2))
    (hn : 2 ≤ n) (hR : p.start ≤ R) (hu : log n < p.H*((R:ℝ)+1))
    (hm : ∀ j, m j = p.W j * R)
    (ht : ∀ Q : ℂ[X], Q.natDegree ≤ 2*(p.K*R) → ∃ i : Fin 3, ∃ y : ℝ,
      ‖((Q*P) %ₘ D).coeff (D.natDegree-1)‖ ≤
        ‖lineSample (512*p.q i) (512*p.r i) (amplitudes n i) (realPole f) m y *
          Q.eval (linePoint (512*p.q i) y)‖)
    (hne : ((hankel D P (p.K*R)).submatrix id e).det ≠ 0) :
    let K := ((p.K*R:ℕ):ℝ)
    let S := ((10000*R:ℕ):ℝ)
    log ‖((hankel D P (p.K*R)).submatrix id e).det‖ + K * S * log 512 ≤
      (((p.main+p.fee:ℕ):ℝ)/1000000) * K * S + K * (K+2) * log 512 := by
  have heq : m = fun j => p.W j * R := funext hm
  subst m
  obtain ⟨l,hl,hb⟩ := scaled_three_line_minor D P e p.q p.r p.s p.ρ (amplitudes n) (scaledPole f)
    (fun j => p.W j * R) (p.L R) hp.inj hp.rhoEq (fun i => (hp.rhoPos i).le)
    (fun i => (hp.qPos i).le) hp.rPos hp.sPos hp.absBound hp.gap hp.poleGap
    (fun i => (hp.decay i).scale R) (fun i => Nat.mul_le_mul_right R (hp.order i))
    (fun i => (amplitudes_pos hn i).le) ht
  rw [← sum_mul,hp.weights] at hb
  obtain ⟨hz,hv⟩ := combined hp hn hR hu hl
  have hk := Nat.mul_pos hp.kPos (hp.startPos.trans_le hR)
  have hf : (1:ℝ) ≤ (p.K*R).factorial := by exact_mod_cast Nat.factorial_pos _
  have hx := norm_pos_iff.mpr hne
  have he := log_le_log (mul_pos (by positivity : (0:ℝ) < 512^((p.K*R)*(10000*R))) hx)
    ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx.le hf) (by positivity)).trans hb)
  rw [log_mul (by positivity) hx.ne', log_mul (by positivity) (mul_pos (by positivity) hz).ne',
    log_mul (by positivity) hz.ne', log_mul (by norm_num) (by positivity),
    log_pow, log_pow, log_pow] at he
  have he₁ := mul_le_mul_of_nonneg_left (overhead hp hR) (Nat.cast_nonneg (α:=ℝ) (p.K*R))
  have he₂ : log 2 ≤ (p.K*R:ℕ)*log 2 := le_mul_of_one_le_left (log_nonneg (by norm_num))
    (by exact_mod_cast hk)
  rw [Nat.cast_mul (p.K*R) (10000*R),Nat.cast_mul (p.K*R) (p.K*R+2),
    Nat.cast_add (p.K*R) 2,Nat.cast_ofNat] at he
  dsimp only
  rw [Nat.cast_add]
  linarith only [he,he₁,he₂,hv]

end Erdos699.Peaks.Eight.Hk.Neighbors
