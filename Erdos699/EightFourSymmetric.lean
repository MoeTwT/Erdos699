module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Symmetric integration on a vertical line

The simple poles need not be absolutely integrable. Pair the values at
opposite heights before integrating. The symmetric integral of a simple
pole is π times the sign of its horizontal displacement.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Vertical
open Filter Topology MeasureTheory
set_option maxHeartbeats 1800000

def symIntegral (f : ℝ → ℂ) (T : ℝ) : ℂ := ∫ y in (0:ℝ)..T, f y + f (-y)

structure Mass (f : ℝ → ℂ) (w : ℂ) : Prop where
  cont : Continuous f
  lim : Tendsto (symIntegral f) atTop (𝓝 ((Real.pi:ℂ)*w))

variable {f g : ℝ → ℂ} {v w : ℂ}

theorem Mass.add (hf : Mass f v) (hg : Mass g w) : Mass (fun y => f y + g y) (v+w) := by
  refine ⟨hf.cont.add hg.cont,?_⟩
  rw [mul_add]
  have h : symIntegral (fun y => f y + g y) = fun T => symIntegral f T + symIntegral g T := by
    funext T
    simp only [symIntegral,add_add_add_comm (f _) (g _) (f _) (g _)]
    exact intervalIntegral.integral_add
      (hf.cont.add (hf.cont.comp continuous_neg) |>.intervalIntegrable _ _)
      (hg.cont.add (hg.cont.comp continuous_neg) |>.intervalIntegrable _ _)
  rw [h]
  exact hf.lim.add hg.lim

theorem Mass.scale (c : ℂ) (hf : Mass f v) : Mass (fun y => c*f y) (c*v) := by
  refine ⟨continuous_const.mul hf.cont,?_⟩
  have h : symIntegral (fun y => c*f y) = fun T => c * symIntegral f T := by
    funext T
    simp only [symIntegral,← mul_add, intervalIntegral.integral_const_mul]
  rw [h,mul_left_comm]
  exact hf.lim.const_mul _

theorem Mass.sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℂ} {W : ι → ℂ}
    (h : ∀ i ∈ s, Mass (F i) (W i)) : Mass (fun y => ∑ i ∈ s, F i y) (∑ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨continuous_const,by simp [
      funext (show ∀ T, symIntegral (fun _ => 0) T = 0 from fun _ => by simp [symIntegral])]⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def ray (a y : ℝ) : ℂ := (a:ℂ) + y * Complex.I

theorem ray_ne {a : ℝ} (ha : a ≠ 0) (y : ℝ) : ray a y ≠ 0 := by
  intro h
  apply ha
  simpa [ray] using congrArg Complex.re h

theorem ray_cont (a : ℝ) : Continuous (ray a) := by unfold ray;fun_prop

theorem symmetric_simple {a : ℝ} (ha : a ≠ 0) (y : ℝ) :
    (ray a y)⁻¹ + (ray a (-y))⁻¹ = (((2/a) * (1+(y/a)^2)⁻¹:ℝ):ℂ) := by
  have hx := ray_ne ha y
  have hy := ray_ne ha (-y)
  have hb : (a:ℂ)^2 + (y:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show a^2+y^2 ≠ 0 by positivity)
  have hc : (a:ℂ) ≠ 0 := by exact_mod_cast ha
  push_cast
  field_simp
  simp only [ray,Complex.ofReal_neg]
  ring_nf
  simp [Complex.I_sq]

theorem partial_simple {a : ℝ} (ha : a ≠ 0) (T : ℝ) :
    symIntegral (fun y => (ray a y)⁻¹) T = ((2*Real.arctan (T/a):ℝ):ℂ) := by
  simp only [symIntegral,symmetric_simple ha,intervalIntegral.integral_ofReal]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun x : ℝ => (1+x^2)⁻¹) ha, integral_inv_one_add_sq,
    zero_div, Real.arctan_zero,sub_zero, smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ ha]

theorem simple_pos {a : ℝ} (ha : 0 < a) : Mass (fun y => (ray a y)⁻¹) 1 := by
  refine ⟨(ray_cont _).inv₀ (ray_ne ha.ne'),?_⟩
  have h := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have ht := h.comp (tendsto_id.atTop_div_const ha)
  have he : symIntegral (fun y => (ray a y)⁻¹) = fun T => ((2*Real.arctan (T/a):ℝ):ℂ) :=
    funext (partial_simple ha.ne')
  rw [he, mul_one]
  simpa only [Function.comp_def,id_eq,show (2:ℝ)*(Real.pi/2) = Real.pi by ring] using
    (Complex.continuous_ofReal.tendsto _).comp (ht.const_mul 2)

theorem simple_neg {a : ℝ} (ha : a < 0) : Mass (fun y => (ray a y)⁻¹) (-1) := by
  have hb := simple_pos (neg_pos.mpr ha)
  refine ⟨(ray_cont _).inv₀ (ray_ne ha.ne),?_⟩
  have he : symIntegral (fun y => (ray a y)⁻¹) = fun T => -symIntegral (fun y => (ray (-a) y)⁻¹) T := by
    funext T
    simp [partial_simple ha.ne,partial_simple (neg_pos.mpr ha).ne',div_neg,Real.arctan_neg]
  rw [he,mul_neg_one]
  simpa only [mul_one] using hb.lim.neg

end Erdos699.Peaks.Eight.FourPoint.Vertical
