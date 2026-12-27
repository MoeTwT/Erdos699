module

public import Erdos699.EightFourSymmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Higher poles have zero symmetric integral

Use an explicit primitive on each pole separately. The two endpoint
values vanish as the height tends to infinity.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Vertical
open Filter Topology MeasureTheory
set_option maxHeartbeats 1800000

private theorem mass_derivative {f F : ℝ → ℂ} (hc : Continuous f)
    (hd : ∀ x, HasDerivAt F (f x) x) (h₁ : Tendsto F atTop (𝓝 0))
    (h₂ : Tendsto F atBot (𝓝 0)) : Mass f 0 := by
  refine ⟨hc,?_⟩
  have he : symIntegral f = fun T => F T - F (-T) := by
    funext T
    have hu (x : ℝ) : HasDerivAt (fun t => F t - F (-t)) (f x + f (-x)) x := by
      have h := (hd x).sub ((hd (-x)).scomp x (hasDerivAt_id' x).neg)
      simpa [Function.comp_def] using! h
    have hi : IntervalIntegrable (fun t => f t + f (-t)) volume 0 T :=
      (hc.add (hc.comp continuous_neg)).intervalIntegrable _ _
    unfold symIntegral
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hu x) hi]
    simp
  rw [he,mul_zero]
  simpa [Function.comp_def] using h₁.sub (h₂.comp tendsto_neg_atTop_atBot)

private theorem ray_top (a : ℝ) : Tendsto (fun y => (ray a y)⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv₀_cobounded.comp
  apply tendsto_norm_atTop_iff_cobounded.mp
  refine tendsto_atTop_mono ?_ tendsto_id
  intro x
  simpa [ray] using (le_abs_self (ray a x).im).trans (Complex.abs_im_le_norm (ray a x))

private theorem ray_bot (a : ℝ) : Tendsto (fun y => (ray a y)⁻¹) atBot (𝓝 0) := by
  apply tendsto_inv₀_cobounded.comp
  apply tendsto_norm_atTop_iff_cobounded.mp
  refine tendsto_atTop_mono ?_ tendsto_neg_atBot_atTop
  intro x
  simpa [ray] using (neg_le_abs (ray a x).im).trans (Complex.abs_im_le_norm (ray a x))

theorem higher {a : ℝ} (ha : a ≠ 0) (s : ℕ) :
    Mass (fun y => ((ray a y)⁻¹)^(s+2)) 0 := by
  let c := -((s:ℂ)+1)*Complex.I
  have hn : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero s))
    Complex.I_ne_zero
  apply mass_derivative (F:=fun y => ((ray a y)⁻¹)^(s+1) * c⁻¹)
    (((ray_cont a).inv₀ (ray_ne ha)).pow _)
  · intro x
    have hd : HasDerivAt (ray a) Complex.I x := by
      simpa only [Complex.ofReal_one, one_mul] using! (((hasDerivAt_id' x).ofReal_comp.mul_const Complex.I).const_add (a:ℂ))
    convert (((hd.inv (ray_ne ha x)).pow (s+1)).mul_const c⁻¹) using 1
    simp only [Pi.pow_apply,Pi.inv_apply,Nat.cast_add,Nat.cast_one, Nat.add_sub_cancel]
    rw [eq_mul_inv_iff_mul_eq₀ hn]
    unfold c
    simp only [div_eq_mul_inv,← inv_pow,pow_add]
    ring
  · simpa using ((ray_top a).pow (s+1)).mul_const c⁻¹
  · simpa using ((ray_bot a).pow (s+1)).mul_const c⁻¹

end Erdos699.Peaks.Eight.FourPoint.Vertical
