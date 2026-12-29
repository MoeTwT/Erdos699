module

public import Erdos699.EightSoloCurveDivide
public import Erdos699.EightSoloCurveTall
public import Erdos699.EightSoloFour
import Mathlib.Tactic.Ring

/-!
# No further root on a line joining two distinct singular grid points

The singularities and a third root would give a line factor. A vertical
factor contradicts the leading Y⁴ coefficient. Otherwise the determinant
of the line is nonzero at (n,j), so the integral cubic quotient vanishes
there. Its small height contradicts the quartic nonvanishing theorem.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact
open Quartic025 ShortSpan LineCover Chord

set_option Elab.async false
set_option maxHeartbeats 1800000

variable {n j t s u v r z : ℕ}

private theorem determinant (t s u v r z : ℕ) :
    ((u:ℤ)-t)*(z-s) - ((v:ℤ)-s)*(r-t) =
      ((r*s+u*z+t*v : ℕ) : ℤ) - ((r*v+t*z+u*s : ℕ) : ℤ) := by
  push_cast
  ring

private theorem nonzero_det (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hline : valid ((t,s),(u,v))) : ((u:ℤ)-t)*(j-s) - ((v:ℤ)-s)*(n-t) ≠ 0 := by
  have h := (value_bounds hij hj hbad hline).1
  change 0 < Nat.dist (n*s+u*j+t*v) (n*v+t*j+u*s) at h
  rw [determinant]
  unfold Nat.dist at h
  omega

private theorem shifted_parts (P : Poly) (hline : valid ((t,s),(u,v)))
    (h1 : P.val t s = 0) (hd1 : (translate P t s).d = 0) (hy1 : (translate P t s).y = 0)
    (h2 : P.val u v = 0) (hd2 : (translate P u v).d = 0) (hy2 : (translate P u v).y = 0)
    (h3 : P.val r z = 0) (hne1 : (r,z) ≠ (t,s)) (hne2 : (r,z) ≠ (u,v))
    (hc : hit r z ((t,s),(u,v))) :
    let R := translate P t s
    let a := (u:ℤ)-t
    let b := (v:ℤ)-s
    R.e = 0 ∧ top4 R a b = 0 ∧ top3 R a b = 0 ∧ top2 R a b = 0 := by
  let R := translate P t s
  have he : R.e = 0 := by
    have hz := translate_val P t s 0 0
    rw [zero_add,zero_add,h1] at hz
    simpa [Poly.val] using hz
  have h12 := hline.2.2.2.2
  change (t,s) ≠ (u,v) at h12
  simp only [ne_eq,Prod.mk.injEq] at h12 hne1 hne2
  have hD := shift_deriv P t s ((u:ℤ)-t) ((v:ℤ)-s)
  rw [sub_add_cancel,sub_add_cancel,hd2,hy2] at hD
  refine ⟨he, parts (x:=(r:ℤ)-t) (y:=(z:ℤ)-s) he hd1 hy1 ?_ hD.1 hD.2 ?_ ?_ ?_ ?_ ?_⟩
  · rw [translate_val,sub_add_cancel,sub_add_cancel,h2]
  · rw [translate_val,sub_add_cancel,sub_add_cancel,h3]
  · omega
  · omega
  · omega
  apply sub_eq_zero.mp
  rw [determinant]
  have heq : r*s+u*z+t*v = r*v+t*z+u*s := of_decide_eq_true hc
  rw [heq,sub_self]

theorem no_third_root (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hk : P.k ≠ 0)
    (hl : ∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145)
    (hp : P.val n j = 0) {t s u v r z : ℕ} (hline : valid ((t,s),(u,v)))
    (h1 : P.val t s = 0) (hd1 : (translate P t s).d = 0) (hy1 : (translate P t s).y = 0)
    (h2 : P.val u v = 0) (hd2 : (translate P u v).d = 0) (hy2 : (translate P u v).y = 0)
    (h3 : P.val r z = 0) (hne1 : (r,z) ≠ (t,s)) (hne2 : (r,z) ≠ (u,v)) :
    ¬hit r z ((t,s),(u,v)) := by
  intro hc
  let R := translate P t s
  let a := (u:ℤ)-t
  let b := (v:ℤ)-s
  have hR : R.e = 0 ∧ top4 R a b = 0 ∧ top3 R a b = 0 ∧ top2 R a b = 0 :=
    shifted_parts P hline h1 hd1 hy1 h2 hd2 hy2 h3 hne1 hne2 hc
  have hv := nonzero_det hij hj hbad hline
  change a*(j-s)-b*(n-t) ≠ 0 at hv
  have hk' : R.k ≠ 0 := hk
  have ha : a ≠ 0 := by
    intro ha
    have hb : b ≠ 0 := by intro hb; simp [ha,hb] at hv
    have hh := hR.2.1
    rw [show top4 R a b = R.k*b^4 by rw [top4,ha]; ring] at hh
    exact mul_ne_zero hk' (pow_ne_zero 4 hb) hh
  have hu : a.natAbs ≤ 7 := by
    have ht : t < 8 := hline.1
    have hu : u < 8 := hline.2.2.1
    unfold a
    omega
  let Q := translate (quo R a b) (-(t:ℤ)) (-(s:ℤ))
  have heq (X Y : ℤ) : a^4*P.val X Y = (a*(Y-s)-b*(X-t))*Q.val X Y := by
    have h := divide hR.1 hd1 hy1 hR.2 (X-t) (Y-s)
    change a^4*(translate P t s).val (X-t) (Y-s) =
      (a*(Y-s)-b*(X-t))*(quo R a b).val (X-t) (Y-s) at h
    rw [translate_val,sub_add_cancel,sub_add_cancel] at h
    unfold Q
    rw [translate_val,← sub_eq_add_neg,← sub_eq_add_neg]
    exact h
  have hQ : Q.val n j = 0 := by
    have e := heq n j
    rw [hp,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hv
  exact Q.no_zero_above hij hj hbad hr (Solo.four_large hij hj hbad hr)
    (quo_nonzero ha hk' _ _) rfl (b:=161) (by decide)
    (quotient_height ha hu rfl heq hl) hQ

end Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact
