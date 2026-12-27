module

public import Erdos699.EightFourJ
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Supporting lines for the real four-pole estimate

The independent variable is the number of points on one line divided
by the total multiplicity. Continuity at zero allows the line to have
no points. Only the open interval is used for differentiation.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Arch
open Set Real

set_option Elab.async false
set_option maxHeartbeats 2800000

def Vp (x : ℝ) := x * (log x - 1)
def Jp (t R a : ℝ) :=
  2*t*log R + (2*t-2*a)*log 2 + Vp t - Vp (2*a-t) + 2*Vp (2*a-2*t) - 2*Vp (a-t)

def term (B R U a M t : ℝ) := B*t + t*(M-t)*log U + J t R a
def grad (B R U a M t : ℝ) := B + (M-2*t)*log U + Jp t R a
def curvature (R U a t : ℝ) :=
  2*log R - 2*log U + 2*log 2 + log t + log (2*a-t) -
    4*log (2*a-2*t) + 2*log (a-t)

private theorem V_eq : V = fun x => x*(x*log x)/2 - 3*x^2/4 := by
  ext x
  unfold V
  ring

private theorem Vp_eq : Vp = fun x => x*log x - x := by
  ext x
  unfold Vp
  ring

@[fun_prop] private theorem continuous_V : Continuous V := by
  rw [V_eq]
  exact ((continuous_id'.mul continuous_mul_log).div_const _).sub
    ((continuous_const.mul (continuous_id'.pow 2)).div_const _)

@[fun_prop] private theorem continuous_Vp : Continuous Vp := by
  rw [Vp_eq]
  exact continuous_mul_log.sub continuous_id'

private theorem continuous_term (B R U a M : ℝ) : Continuous (term B R U a M) := by
  unfold term J
  fun_prop

private theorem continuous_grad (B R U a M : ℝ) : Continuous (grad B R U a M) := by
  unfold grad Jp
  fun_prop

private theorem derive_V {x : ℝ} (hx : 0 < x) : HasDerivAt V (Vp x) x := by
  rw [V_eq]
  have hd := hasDerivAt_id' x
  convert (((hd.mul (hasDerivAt_mul_log hx.ne')).div_const 2).sub
    (((hd.pow 2).const_mul 3).div_const 4)) using 1
  unfold Vp
  ring

private theorem derive_Vp {x : ℝ} (hx : 0 < x) : HasDerivAt Vp (log x) x := by
  rw [Vp_eq]
  simpa [Pi.sub_def] using (hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id' x)

private theorem derive_term {t a : ℝ} (B R U M : ℝ) (ht : 0 < t) (ha : t < a) :
    HasDerivAt (term B R U a M) (grad B R U a M t) t := by
  have hd := hasDerivAt_id' t
  have h₁ := (derive_V (show 0 < 2*a-t by linarith)).comp t (hd.const_sub (2*a))
  have h₂ := (derive_V (show 0 < 2*a-2*t by linarith)).comp t
    ((hd.const_mul 2).const_sub (2*a))
  have h₃ := (derive_V (sub_pos.mpr ha)).comp t (hd.const_sub a)
  have h₀ := ((hd.pow 2).mul_const (log R)).add
    (((hd.pow 2).sub ((hd.const_mul 2).mul_const a)).mul_const (log 2))
  have hj := (((((h₀.add (derive_V ht)).add h₁).sub h₂).sub_const (2*V a)).add
    (h₃.const_mul 2))
  have hp := ((hd.const_mul B).add ((hd.mul (hd.const_sub M)).mul_const (log U))).add hj
  convert hp using 1
  · funext x
    simp only [term, J, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
  · unfold grad Jp
    ring

private theorem derive_grad {t a : ℝ} (B R U M : ℝ) (ht : 0 < t) (ha : t < a) :
    HasDerivAt (grad B R U a M) (curvature R U a t) t := by
  have hd := hasDerivAt_id' t
  have h₁ := (derive_Vp (show 0 < 2*a-t by linarith)).comp t (hd.const_sub (2*a))
  have h₂ := (derive_Vp (show 0 < 2*a-2*t by linarith)).comp t
    ((hd.const_mul 2).const_sub (2*a))
  have h₃ := (derive_Vp (sub_pos.mpr ha)).comp t (hd.const_sub a)
  have h₀ := ((hd.const_mul 2).mul_const (log R)).add
    (((hd.const_mul 2).sub_const (2*a)).mul_const (log 2))
  have hj := ((((h₀.add (derive_Vp ht)).sub h₁).add (h₂.const_mul 2)).sub (h₃.const_mul 2))
  have hp := ((((hd.const_mul 2).const_sub M).mul_const (log U)).const_add B).add hj
  convert hp using 1
  · funext x
    simp only [grad, Jp, Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  · unfold curvature
    ring

theorem curvature_nonpos {R U a M t : ℝ} (hR : 0 < R) (hU : 0 < U) (ha : M < a)
    (hc : R^2*M*(2*a-M) ≤ U^2*4*(a-M)^2) (ht : t ∈ Ioo 0 M) :
    curvature R U a t ≤ 0 := by
  obtain ⟨ht,hM⟩ := ht
  have hx : 0 < a-t := by linarith
  have hz : 0 < 2*a-t := by linarith
  have hv : t*(2*a-t) ≤ M*(2*a-M) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hM.le)
      (show 0 ≤ 2*a-M-t by linarith)]
  have he : R^2*t*(2*a-t) ≤ U^2*4*(a-t)^2 := by
    refine le_trans ?_ (hc.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr ha.le) (by linarith) 2) (by positivity)))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hv (sq_nonneg R)
  have hh := log_le_log (show 0 < R^2*t*(2*a-t) by positivity) he
  rw [log_mul (by positivity) hz.ne',log_mul (by positivity) ht.ne',log_pow,
    log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity) (by norm_num),log_pow] at hh
  have h₂ : log (2*a-2*t) = log 2 + log (a-t) := by
    rw [← log_mul (by norm_num) hx.ne']
    ring_nf
  have h₄ : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  unfold curvature
  push_cast at hh
  linarith only [hh,h₂,h₄]

theorem grad_anti {R U a M : ℝ} (B : ℝ) (hR : 0 < R) (hU : 0 < U) (ha : M < a)
    (hc : R^2*M*(2*a-M) ≤ U^2*4*(a-M)^2) :
    AntitoneOn (grad B R U a M) (Icc 0 M) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f':=curvature R U a)
    (convex_Icc _ _) (continuous_grad _ _ _ _ _).continuousOn ?_ ?_
  · rw [interior_Icc]
    intro t ht
    exact (derive_grad B R U M ht.1 (ht.2.trans ha)).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun _ ht => curvature_nonpos hR hU ha hc ht

theorem concave {R U a M : ℝ} (B : ℝ) (hR : 0 < R) (hU : 0 < U) (ha : M < a)
    (hc : R^2*M*(2*a-M) ≤ U^2*4*(a-M)^2) :
    ConcaveOn ℝ (Icc 0 M) (term B R U a M) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f':=grad B R U a M) (f'':=curvature R U a)
    (convex_Icc _ _) (continuous_term _ _ _ _ _).continuousOn ?_ ?_ ?_
  · rw [interior_Icc]
    exact fun _ ht => (derive_term B R U M ht.1 (ht.2.trans ha)).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun _ ht => (derive_grad B R U M ht.1 (ht.2.trans ha)).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun _ ht => curvature_nonpos hR hU ha hc ht

theorem tangent {R U a M x t : ℝ} (B : ℝ) (hR : 0 < R) (hU : 0 < U) (ha : M < a)
    (hc : R^2*M*(2*a-M) ≤ U^2*4*(a-M)^2)
    (hx : x ∈ Icc 0 M) (ht : t ∈ Icc 0 M) :
    term B R U a M t ≤ term B R U a M x + grad B R U a M x * (t-x) := by
  have hg := grad_anti B hR hU ha hc
  have hf := continuous_term B R U a M
  rcases lt_trichotomy t x with h | rfl | h
  · obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope _ (grad B R U a M) h
      hf.continuousOn (fun y hy => derive_term B R U M (ht.1.trans_lt hy.1)
        (hy.2.trans_le hx.2 |>.trans ha))
    have hs := hg ⟨ht.1.trans hc'.1.le,hc'.2.le.trans hx.2⟩ hx hc'.2.le
    rw [he,le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · simp
  · obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope _ (grad B R U a M) h
      hf.continuousOn (fun y hy => derive_term B R U M (hx.1.trans_lt hy.1)
        (hy.2.trans_le ht.2 |>.trans ha))
    have hs := hg hx ⟨hx.1.trans hc'.1.le,hc'.2.le.trans ht.2⟩ hc'.1.le
    rw [he,div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]

end Erdos699.Peaks.Eight.FourPoint.Arch
