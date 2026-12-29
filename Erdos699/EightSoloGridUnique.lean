module

public import Erdos699.EightSoloGridDoubleRow
public import Erdos699.EightSoloCurveSecant
import all Erdos699.EightSoloCurveChord
import all Erdos699.EightSoloCurveSecant
import Mathlib.Tactic.Ring

/-!
# A triple point is the only singular grid point

The line joining a triple point to a second singular point would have
intersection multiplicity at least five. Euler's identity forces the
quadratic, cubic and quartic parts all to vanish on this direction.
Dividing by the line would give a small cubic vanishing at the candidate.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open ShortSpan Quartic025 LineCover JointForm.SoloGrid.Contact
open JointForm.SoloGrid.Contact.Chord

set_option Elab.async false
set_option maxHeartbeats 1800000

variable {n j t s u v : ℕ}

private theorem triple_parts (P : Poly) (htr : TriplePoint P t s) (hsg : Singular P u v) :
    let R := translate P t s
    let a := (u:ℤ)-t
    let b := (v:ℤ)-s
    R.e = 0 ∧ top4 R a b = 0 ∧ top3 R a b = 0 ∧ top2 R a b = 0 := by
  let R := translate P t s
  let a := (u:ℤ)-t
  let b := (v:ℤ)-s
  have he : R.e = 0 := by
    have hz := translate_val P t s 0 0
    rw [zero_add,zero_add,htr.1.1] at hz
    simpa [Poly.val] using hz
  have hd : R.d = 0 := htr.1.2.1
  have hy : R.y = 0 := htr.1.2.2
  have hf : R.val a b = 0 := by
    unfold R a b
    rw [translate_val,sub_add_cancel,sub_add_cancel,hsg.1]
  have hz := shift_deriv P t s ((u:ℤ)-t) ((v:ℤ)-s)
  rw [sub_add_cancel,sub_add_cancel,hsg.2.1,hsg.2.2] at hz
  have h2 : top2 R a b = 0 := by
    have hU : R.u = 0 := htr.2.2.2
    have hX : R.x = 0 := htr.2.2.1
    have hC : R.c = 0 := htr.2.1
    simp [top2,hU,hX,hC]
  have hval : top4 R a b + top3 R a b + top2 R a b = 0 := by
    have h := scaled R a b 1 he hd hy
    simpa only [hf,mul_zero,one_pow,one_mul] using h.symm
  have hv := euler R a b
  change (translate R a b).d = 0 ∧ (translate R a b).y = 0 at hz
  rw [hz.1,hz.2,hd,hy,mul_zero,mul_zero,add_zero,sub_zero,sub_zero] at hv
  have h4 : top4 R a b = 0 := by omega
  have h3 : top3 R a b = 0 := by omega
  exact ⟨he,h4,h3,h2⟩

theorem triple_unique (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j)
    (ht : t < 8) (hs : s ≤ t) (htr : TriplePoint P t s)
    (hu : u < 8) (hv : v ≤ u) (hsg : Singular P u v) :
    (u,v) = (t,s) := by
  by_contra hne
  have hline : valid ((t,s),(u,v)) := ⟨ht,hs,hu,hv,Ne.symm hne⟩
  let R := translate P t s
  let a := (u:ℤ)-t
  let b := (v:ℤ)-s
  have hR : R.e = 0 ∧ top4 R a b = 0 ∧ top3 R a b = 0 ∧ top2 R a b = 0 :=
    triple_parts P htr hsg
  have hdet := nonzero_det hij hj hbad hline
  change a*(j-s)-b*(n-t) ≠ 0 at hdet
  have hk : R.k ≠ 0 := hc.1
  have ha : a ≠ 0 := by
    intro ha
    have hb : b ≠ 0 := by intro hb; simp [ha,hb] at hdet
    have hh := hR.2.1
    rw [show top4 R a b = R.k*b^4 by rw [top4,ha]; ring] at hh
    exact mul_ne_zero hk (pow_ne_zero 4 hb) hh
  have hab : a.natAbs ≤ 7 := by unfold a; omega
  let Q := translate (quo R a b) (-(t:ℤ)) (-(s:ℤ))
  have heq (X Y : ℤ) : a^4*P.val X Y = (a*(Y-s)-b*(X-t))*Q.val X Y := by
    have h := divide hR.1 htr.1.2.1 htr.1.2.2 hR.2 (X-t) (Y-s)
    change a^4*(translate P t s).val (X-t) (Y-s) =
      (a*(Y-s)-b*(X-t))*(quo R a b).val (X-t) (Y-s) at h
    rw [translate_val,sub_add_cancel,sub_add_cancel] at h
    unfold Q
    rw [translate_val,← sub_eq_add_neg,← sub_eq_add_neg]
    exact h
  have hQ : Q.val n j = 0 := by
    have e := heq n j
    rw [hc.2.2.1,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hdet
  exact Q.no_zero_above hij hj hbad hr (four_large hij hj hbad hr)
    (quo_nonzero ha hk _ _) rfl (b:=161) (by decide)
    (quotient_height ha hab rfl heq hc.2.1) hQ

end Erdos699.Peaks.Eight.Solo
