module

public import Erdos699.EightNeighborHighScale
import all Erdos699.EightNeighborHighScale
import all Erdos699.EightNeighborLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Separate heights for the denominator and the real minor

Let R be the floor of log n divided by H. Use the tangents at a
slightly larger height than H. Only the part of H (R + 1) that exceeds
the tangent height times R is charged as a rounding error.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors.ShiftedScale
open Polynomial Real Finset FourPoint Nine
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000000000

structure Estimate (f : Frame) (p : LinePlan) (H δ u : ℕ) : Prop extends Valid f p where
  leHeight : H ≤ p.H
  adjust : H*(p.start+1) ≤ p.H*p.start + δ
  minOffset : 7 ≤ δ
  feeOne : 1 ≤ u
  costBound : 100*(δ+51) + p.start ≤ u*p.start

variable {f : Frame} {p : LinePlan} {H δ u : ℕ}

private theorem overhead (hp : Estimate f p H δ u) {R : ℕ} (hR : p.start ≤ R) :
    let S := ((10000*R:ℕ):ℝ)
    log 2 + log 121 + log 6 + δ + 13/6 + 2*log S ≤ S*(u/1000000) := by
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
  have hfee : 100*((δ:ℝ)+51)+p.start ≤ (u:ℝ)*p.start := by exact_mod_cast hp.costBound
  have hmul := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α:=ℝ) |>.mpr hR)
    (sub_nonneg.mpr (show (1:ℝ) ≤ u by exact_mod_cast hp.feeOne))
  have hss : S = 10000*(R:ℝ) := by simp only [S,Nat.cast_mul,Nat.cast_ofNat]
  have hsfee : S*(u/1000000) = (R:ℝ)*u/100 := by rw [hss]; ring
  rw [hsfee]
  linarith only [hS,hss,hx,ha,hb,hc,log_two_lt_d9,hfee,hmul]

private theorem amplitude_log (hp : Estimate f p H δ u) {n R : ℕ} (hR : p.start ≤ R)
    (hu : log n < H*((R:ℝ)+1)) (i : Fin 3) :
    log (amplitudes n i) ≤ (if i=0 then p.H*(R:ℝ) else 0) + δ := by
  have h7 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7)
  have hH : (7:ℝ) ≤ δ := by exact_mod_cast hp.minOffset
  fin_cases i
  · change log (n:ℝ) ≤ p.H*(R:ℝ)+δ
    have haux : H*(R+1) ≤ p.H*R + δ := by
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hR
      rw [hv, Nat.add_right_comm p.start v 1, Nat.mul_add, Nat.mul_add p.H]
      exact (Nat.add_le_add hp.adjust (Nat.mul_le_mul_right v hp.leHeight)).trans_eq
        (Nat.add_right_comm _ _ _)
    exact hu.le.trans (by exact_mod_cast haux)
  · change log 7 ≤ 0+(δ:ℝ)
    linarith only [h7,hH]
  · change log 7 ≤ 0+(δ:ℝ)
    linarith only [h7,hH]

private theorem one_line (hp : Estimate f p H δ u) {n R : ℕ} (hn : 2 ≤ n) (hR : p.start ≤ R)
    (hu : log n < H*((R:ℝ)+1)) (i : Fin 3) {l : ℕ} (hl : l ≤ p.K*R) :
    log ((6*amplitudes n i)^l *
      groupCost (p.q i) (p.r i) (p.ρ i) (scaledPole f) (fun j => p.W j * R) (p.K*R) l (p.L R i)) ≤
      ((10000*R:ℕ):ℝ)^2 * cost f p i ((l:ℝ)/((10000*R:ℕ):ℝ)) +
      (l:ℝ) * (log 6 + δ + 13/6 + 2*log ((10000*R:ℕ):ℝ)) := by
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
  have ha := mul_le_mul_of_nonneg_left (amplitude_log hp hR hu i) (Nat.cast_nonneg (α:=ℝ) l)
  linarith only [ha]

private theorem combined (hp : Estimate f p H δ u) {n R : ℕ} {l : Fin 3 → ℕ}
    (hn : 2 ≤ n) (hR : p.start ≤ R) (hu : log n < H*((R:ℝ)+1)) (hl : ∑ i, l i = p.K*R) :
    let Z := ∏ i, (6 * amplitudes n i) ^ l i *
      groupCost (p.q i) (p.r i) (p.ρ i) (scaledPole f) (fun j => p.W j * R) (p.K*R) (l i) (p.L R i)
    0 < Z ∧ log Z ≤ ((p.K*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) * (p.main/1000000) +
      ((p.K*R:ℕ):ℝ) * (log 6 + δ + 13/6 + 2*log ((10000*R:ℕ):ℝ)) := by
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

theorem scaled_log (hp : Estimate f p H δ u) {n R : ℕ} {m : Fin 4 → ℕ} (D P : ℂ[X])
    (e : Fin (p.K*R) ↪ Fin (p.K*R+2))
    (hn : 2 ≤ n) (hR : p.start ≤ R) (hu : log n < H*((R:ℝ)+1))
    (hm : ∀ j, m j = p.W j * R)
    (ht : ∀ Q : ℂ[X], Q.natDegree ≤ 2*(p.K*R) → ∃ i : Fin 3, ∃ y : ℝ,
      ‖((Q*P) %ₘ D).coeff (D.natDegree-1)‖ ≤
        ‖lineSample (512*p.q i) (512*p.r i) (amplitudes n i) (realPole f) m y *
          Q.eval (linePoint (512*p.q i) y)‖)
    (hne : ((hankel D P (p.K*R)).submatrix id e).det ≠ 0) :
    let K := ((p.K*R:ℕ):ℝ)
    let S := ((10000*R:ℕ):ℝ)
    log ‖((hankel D P (p.K*R)).submatrix id e).det‖ + K * S * log 512 ≤
      (((p.main+u:ℕ):ℝ)/1000000) * K * S + K * (K+2) * log 512 := by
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

variable {g : Frame} {A : ℤ}

private theorem budget_log (hp : Estimate g p H δ u) (hA : Budget {p with fee := u} A) {R : ℕ} (hR : p.start ≤ R)
    {x : ℝ}
    (hx : let K := ((p.K*R:ℕ):ℝ)
          let S := ((10000*R:ℕ):ℝ)
          x + K * S * log 512 ≤
            (((p.main+u:ℕ):ℝ)/1000000) * K * S + K * (K+2) * log 512) :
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
    (((p.main+u:ℕ):ℝ)/1000000)).trans hA.2
  change (((p.main+u:ℕ):ℝ)/1000000) -
    (1-p.μ-2/(10000*(p.start:ℝ))) * log 512 ≤ (A:ℝ)/1000000 at hprice
  have hbill := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprice hk) hs
  have herr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hk)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 512))
  change x + K*S*log 512 ≤ _ * K * S + K*(K+2)*log 512 at hx
  change x ≤ (A:ℝ)/1000000 * K * S
  linarith only [hx,hbill,herr]

theorem minor_log (hp : Estimate g p H δ u) (hA : Budget {p with fee := u} A) {n R a b : ℕ} {m : Fin 4 → ℕ}
    {c : Fin 4 → ℚ} {P : ℚ[X]} (e : Fin (p.K*R) ↪ Fin (p.K*R+2))
    (hn : 2 ≤ n) (hR : p.start ≤ R) (hu : log n < H*((R:ℝ)+1))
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

theorem arch_of_valid (hp : Estimate g p H δ u) (hA : Budget {p with fee := u} A)
    (hk₀ : p.K < p.W 0) (hk₂ : p.K < p.W 2) (hz : p.W 3 = 0) :
    ArchBound g (p.W 0) (p.W 1) (p.W 2) p.K H p.start A := by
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


open Real35Third in
private theorem arch35 : ArchBound f35 2629 2837 4534 160 59782 12752 (-1703051) := by
  have hv : Estimate f35 {plan with start := 12752} 59782 7 2 :=
    ⟨HighScale.rescale valid (by decide) (by decide) (by decide),
      by decide, by decide, by decide, by decide, by decide⟩
  have hA : Budget {plan with start := 12752, fee := 2} (-1703051) := by
    norm_num [Budget, LinePlan.μ, plan]
  exact @arch_of_valid _ _ _ _ _ _ hv hA (by decide) (by decide) (by decide)

open Real57Second in
private theorem arch57 : ArchBound f57 2345 2979 4676 288 28694 26571 (-416649) := by
  have hv : Estimate f57 {plan with start := 26571} 28694 2123 10 :=
    ⟨HighScale.rescale valid (by decide) (by decide) (by decide),
      by decide, by decide, by decide, by decide, by decide⟩
  have hA : Budget {plan with start := 26571, fee := 10} (-416649) := by
    norm_num [Budget, LinePlan.μ, plan]
  exact @arch_of_valid _ _ _ _ _ _ hv hA (by decide) (by decide) (by decide)

open HighScale

theorem high57 {n : ℕ} {w : Quad}
    (hn : 2^1100000000 ≤ n) (hin : JointSlots.Input n w) :
    4983750000000 ≤ price57 5324 7021 288 28694 (levels n).d (levels n).c := by
  have ht : PairRank 2345 2979 4676 0 288 26571 81726 := permute_rank rank57 le_rfl
  exact HighScale.large_price_lower57 (n:=n) (w:=w) (x:=2345) (y:=2979) (z:=4676) (k:=288)
    (H:=28694) (r:=26571) (A:=-416649) (B:=81726) (C:=498375) ht arch57 (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hn hin

theorem high35 {n : ℕ} {w : Quad}
    (hn : 2^1100000000 ≤ n) (hin : JointSlots.Input n w) :
    18070380000000 ≤ price35 5466 7163 160 59782 (levels n).b (levels n).c := by
  exact HighScale.large_price_lower35 (n:=n) (w:=w) (x:=2629) (y:=2837) (z:=4534) (k:=160)
    (H:=59782) (r:=12752) (A:=-1703051) (B:=103987) (C:=1807038) rank35 arch35 (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hn hin

theorem corner {n : ℕ} {w : Quad}
    (hn : 2^1100000000 ≤ n) (hin : JointSlots.Input n w) :
    (levels n).c < 771239 ∨ ((levels n).d < 684676 ∧ (levels n).b < 670676) := by
  by_cases hc : (levels n).c < 771239
  · exact .inl hc
  refine .inr ⟨?_,?_⟩
  · by_contra! hd
    have h := (high57 hn hin).trans (price57_anti (by decide) hd (le_of_not_gt hc))
    exact (by decide +kernel : ¬4983750000000 ≤ price57 5324 7021 288 28694 684676 771239) h
  · by_contra! hb
    have h := (high35 hn hin).trans (price35_anti (by decide) hb (le_of_not_gt hc))
    exact (by decide +kernel : ¬18070380000000 ≤ price35 5466 7163 160 59782 670676 771239) h

open Slots PeakBoundary in
theorem corner5102 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    (levels n).c < 771239 ∨ ((levels n).d < 684676 ∧ (levels n).b < 670676) := by
  choose pos ht hd using fun p => Slots.locate (by decide : 1 ≤ 8) n p
  have he : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  exact corner (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr)))
    (JointSlots.input hij hj hbad he (hd 2) (hd 3) (hd 5) (hd 7))

end Erdos699.Peaks.Eight.Hk.Neighbors.ShiftedScale
