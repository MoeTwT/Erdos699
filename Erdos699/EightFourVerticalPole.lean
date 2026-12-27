module

public import Erdos699.EightFourHigher
public import Erdos699.EightFourRealLines
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# Integrating a single principal part
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Vertical
open Polynomial Finset
set_option maxHeartbeats 1800000

def side (a : ℝ) : ℂ := if 0 < a then 1 else -1

theorem term {a : ℝ} (ha : a ≠ 0) {i m : ℕ} (hi : i < m) :
    Mass (fun y => (ray a y)^i / (ray a y)^m)
      (if i = m-1 then side a else 0) := by
  have ht (y : ℝ) : (ray a y)^i / (ray a y)^m = ((ray a y)⁻¹)^(m-i) := by
    rw [inv_pow, pow_sub₀ _ (ray_ne ha y) hi.le,← div_eq_mul_inv,inv_div]
  simp only [ht]
  split
  next h =>
    simp only [show m-i = 1 by omega,pow_one]
    rcases lt_or_gt_of_ne ha with h|h
    · rw [side,ite_eq_right (not_lt.mpr h.le)]; exact simple_neg h
    · rw [side,ite_eq_left h]; exact simple_pos h
  next h =>
    rw [show m-i = (m-i-2)+2 by omega]
    exact higher ha _

theorem line_sub (q t y : ℝ) : linePoint q y - (t:ℂ) = ray (q-t) y := by
  simp only [linePoint,ray,Complex.ofReal_sub]
  ring

theorem pole {q t : ℝ} (hq : q ≠ t) {m : ℕ} {R : ℂ[X]} (hd : R.natDegree < m) :
    Mass (fun y => R.eval (linePoint q y) / (linePoint q y - (t:ℂ))^m)
      (R.coeff (m-1) * side (q-t)) := by
  let A := taylor (t:ℂ) R
  have ha : A.natDegree < m := by simpa [A] using hd
  have htop : A.coeff (m-1) = R.coeff (m-1) := by
    by_cases h : R.natDegree = m-1
    · rw [← h]; exact coeff_taylor_natDegree _ _
    · rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < m-1 by
        rw [show A.natDegree = R.natDegree by exact natDegree_taylor _ _]; omega),
        coeff_eq_zero_of_natDegree_lt (show R.natDegree < m-1 by omega)]
  let f := fun (i : ℕ) (y : ℝ) => A.coeff i * (ray (q-t) y ^ i / ray (q-t) y ^ m)
  let w := fun i => A.coeff i * (if i = m-1 then side (q-t) else 0)
  have hs (i) (hi : i ∈ range m) : Mass (f i) (w i) :=
    (term (sub_ne_zero.mpr hq) (mem_range.mp hi)).scale _
  have hf : (fun y => ∑ i ∈ range m, f i y) =
      fun y => R.eval (linePoint q y) / (linePoint q y - (t:ℂ))^m := by
    funext y
    have he : R.eval (linePoint q y) = A.eval (linePoint q y - (t:ℂ)) :=
      (taylor_eval_sub _ _ _).symm
    rw [he,line_sub]
    conv_rhs => lhs; rw [as_sum_range_C_mul_X_pow' _ ha]
    simp only [f,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.sum_div,mul_div_assoc]
  have hw : (∑ i ∈ range m, w i) = R.coeff (m-1) * side (q-t) := by
    simp [w,htop,show m-1 < m by omega]
  have h := Mass.sum hs
  rwa [hf,hw] at h

end Erdos699.Peaks.Eight.FourPoint.Vertical
