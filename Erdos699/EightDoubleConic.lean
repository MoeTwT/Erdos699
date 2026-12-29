module

public import Erdos699.EightDoubleBox
import Erdos699.EightFiveMoments
import Mathlib.Tactic.Ring

/-! # Consequences of a three-dimensional family of residual conics -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Wide
open Finset MvPolynomial

set_option Elab.async false
set_option maxHeartbeats 1600000

def Rich (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ T : Finset Exp2, T.card ≤ 2 → ∃ R : Biv, R ≠ 0 ∧ R.totalDegree ≤ 2 ∧
    (∀ d ∈ T, R.coeff d = 0) ∧ ∀ p ∈ S, eval ![(p.1:ℤ),(p.2:ℤ)] R = 0

private theorem cases_two {R : Biv} (hd : R.totalDegree ≤ 2) (i : Exp2) (hi : i ∈ R.support) :
    i = expPair 0 0 ∨ i = expPair 1 0 ∨ i = expPair 0 1 ∨
    i = expPair 2 0 ∨ i = expPair 1 1 ∨ i = expPair 0 2 := by
  have h := mem_indices.mp (support_le hd hi)
  have he : i = expPair (i 0) (i 1) := by
    ext j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp
  have hh : (i 0 = 0 ∧ i 1 = 0) ∨ (i 0 = 1 ∧ i 1 = 0) ∨ (i 0 = 0 ∧ i 1 = 1) ∨
      (i 0 = 2 ∧ i 1 = 0) ∨ (i 0 = 1 ∧ i 1 = 1) ∨ (i 0 = 0 ∧ i 1 = 2) := by omega
  rcases hh with h|h|h|h|h|h <;> rw [h.1, h.2] at he <;> simp [he]

private def v (R : Biv) (i j : ℕ) : ℤ := R.coeff (expPair i j)

private theorem eval_six {R : Biv} (hd : R.totalDegree ≤ 2) (x y : ℤ) :
    eval ![x,y] R = v R 0 0 + v R 1 0*x + v R 0 1*y +
      v R 2 0*x^2 + v R 1 1*x*y + v R 0 2*y^2 := by
  have hw (a b : ℕ) : v R a b =
      ∑ i ∈ R.support, if i 0 = a ∧ i 1 = b then R.coeff i else 0 := by
    have hh (i : Exp2) : (i 0 = a ∧ i 1 = b) ↔ i = expPair a b := by
      constructor
      · intro h
        ext j
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [h]
      rintro rfl
      simp
    simp only [hh, sum_ite_eq', v]
    split
    · rfl
    next hn => exact notMem_support_iff.mp hn
  rw [eval_xy_sum]
  simp only [hw, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rcases cases_two hd i hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp

private theorem conic_ne {R : Biv} (hn : R ≠ 0) (hd : R.totalDegree ≤ 2)
    (a : v R 0 0 = 0) (b : v R 1 0 = 0) (c : v R 0 1 = 0)
    (u : v R 2 0 = 0) (e : v R 1 1 = 0) (f : v R 0 2 = 0) : False := by
  obtain ⟨i, hi⟩ := support_nonempty.mpr hn
  have he := mem_support_iff.mp hi
  rcases cases_two hd i hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact he a
  · exact he b
  · exact he c
  · exact he u
  · exact he e
  · exact he f

private theorem affine {a b x y : ℤ} (h : x ≠ y) (hx : a + b*x = 0) (hy : a + b*y = 0) :
    a = 0 ∧ b = 0 := by
  have hz : b * (x-y) = 0 := by rw [mul_sub, ← add_sub_add_left_eq_sub _ _ a, hx, hy, sub_self]
  have hb := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr h)
  exact ⟨by simpa [hb] using hx, hb⟩

private theorem quadratic {a b c x y z : ℤ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : a+b*x+c*x^2 = 0) (hy : a+b*y+c*y^2 = 0) (hz : a+b*z+c*z^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have step (u : ℤ) (hu : x ≠ u) (hv : a+b*u+c*u^2 = 0) :
      b+c*x+c*u = 0 := by
    apply (mul_eq_zero.mp (show (b+c*x+c*u)*(x-u) = 0 from ?_)).resolve_right (sub_ne_zero.mpr hu)
    calc
      _ = (a+b*x+c*x^2) - (a+b*u+c*u^2) := by ring
      _ = _ := by rw [hx,hv,sub_self]
  obtain ⟨hb, hc⟩ := affine hyz (step y hxy hy) (step z hxz hz)
  simp only [hc,zero_mul,add_zero] at hb
  exact ⟨by simpa [hb,hc] using hx, hb, hc⟩

end Erdos699.Peaks.Eight.Quint.Wide
