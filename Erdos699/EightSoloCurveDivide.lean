module

public import Erdos699.EightSoloCurveChord
import Mathlib.Tactic.Ring

/-!
# Integral division by a line of rational slope

After multiplying by the fourth power of the horizontal displacement,
the quotient is integral. Its Y³ coefficient is the old Y⁴ coefficient
times the cube of that displacement. A fourth finite difference bounds
the quotient also at points where the divisor vanishes.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact.Chord
open Quartic025
set_option Elab.async false
set_option maxHeartbeats 2000000

def quo (P : Poly) (a b : ℤ) : Poly :=
  ⟨0, 0, a^3*P.k, 0, a^2*b*P.k+a^3*P.p, a^3*P.q,
   0, a*b^2*P.k+a^2*b*P.p+a^3*P.r, a^2*b*P.q+a^3*P.s, a^3*P.u,
   0, b^3*P.k+a*b^2*P.p+a^2*b*P.r+a^3*P.v, a*b^2*P.q+a^2*b*P.s+a^3*P.w,
   a^2*b*P.u+a^3*P.x, a^3*P.y⟩

theorem divide {P : Poly} {a b : ℤ} (he : P.e = 0) (hd : P.d = 0) (hy : P.y = 0)
    (hc : top4 P a b = 0 ∧ top3 P a b = 0 ∧ top2 P a b = 0) (X Y : ℤ) :
    a^4 * P.val X Y = (a*Y-b*X) * (quo P a b).val X Y := by
  calc
    _ = (a*Y-b*X) * (quo P a b).val X Y +
        top4 P a b*X^4 + a*top3 P a b*X^3 + a^2*top2 P a b*X^2 := by
      unfold quo Poly.val top4 top3 top2
      dsimp only
      rw [he,hd,hy]
      ring
    _ = _ := by rw [hc.1,hc.2.1,hc.2.2]; ring

theorem quo_nonzero {P : Poly} {a b : ℤ} (ha : a ≠ 0) (hk : P.k ≠ 0) (t s : ℤ) :
    ∃ x y : ℤ, (translate (quo P a b) (-t) (-s)).val x y ≠ 0 := by
  by_contra! h
  let Q := quo P a b
  have z (y : ℤ) : Q.val 0 y = 0 := by
    have hz := h t (y+s)
    rw [translate_val,add_neg_cancel,add_neg_cancel_right] at hz
    exact hz
  have e : Q.val 0 3 - 3*Q.val 0 2 + 3*Q.val 0 1 - Q.val 0 0 = 6*(a^3*P.k) := by
    unfold Q quo Poly.val
    dsimp only
    ring
  rw [z,z,z,z] at e
  have hn : 6 * (a^3*P.k) ≠ 0 := mul_ne_zero (by decide) (mul_ne_zero (pow_ne_zero _ ha) hk)
  exact hn (by omega)

private theorem difference (Q : Poly) (hk : Q.k = 0) (x y : ℤ) :
    Q.val x y = 4*Q.val x (y+1) - 6*Q.val x (y+2) +
      4*Q.val x (y+3) - Q.val x (y+4) := by
  simp only [Poly.val,hk]
  ring

theorem quotient_height {P Q : Poly} {a b t s : ℤ} (ha : a ≠ 0) (hu : a.natAbs ≤ 7)
    (hk : Q.k = 0)
    (h : ∀ X Y : ℤ, a^4*P.val X Y = (a*(Y-s)-b*(X-t))*Q.val X Y)
    (hl : ∀ x : ℕ, x < 12 → ∀ y : ℕ, y < 12 → (P.val x y).natAbs ≤ 2^145) :
    ∀ x : ℕ, x < 8 → ∀ y : ℕ, y ≤ x → (Q.val x y).natAbs ≤ 2^161 := by
  intro x hx y hy
  have off (u : ℕ) (hub : u < 12) (hne : a*((u:ℤ)-s)-b*(x-t) ≠ 0) :
      (Q.val x u).natAbs ≤ 2^157 := by
    have e := congrArg Int.natAbs (h x u)
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_mul] at e
    apply (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hne)).trans
    rw [← e]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left hu 4) (hl x (by omega) u hub)).trans (by decide)
  by_cases he : a*((y:ℤ)-s)-b*(x-t) = 0
  · have next (i : ℕ) (hi : 0 < i) (hi' : i ≤ 4) :
        (Q.val x ((y:ℤ)+i)).natAbs ≤ 2^157 := by
      rw [← Nat.cast_add]
      apply off _ (by omega)
      rw [Nat.cast_add,show a*((y:ℤ)+i-s)-b*(x-t) =
        a*((y:ℤ)-s)-b*(x-t)+a*i by ring,he,zero_add]
      exact mul_ne_zero ha (by omega)
    have h1 := next 1 (by decide) (by decide)
    have h2 := next 2 (by decide) (by decide)
    have h3 := next 3 (by decide) (by decide)
    have h4 := next 4 (by decide) (by decide)
    simp only [Nat.cast_one,Nat.cast_ofNat] at h1 h2 h3 h4
    rw [difference Q hk (x:ℤ) (y:ℤ)]
    omega
  exact (off y (by omega) he).trans (by decide)

end Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact.Chord
