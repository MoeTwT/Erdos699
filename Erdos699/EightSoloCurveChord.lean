module

public import Erdos699.EightSoloGridJetPoly
import Mathlib.Tactic.Ring

/-!
# A quartic on a line through two singular points

Translate the first point to the origin. On the line with direction
(a,b) the three remaining homogeneous parts are in ratio 1, -2, 1.
An additional distinct root forces all three to vanish. Homogeneous
coordinates for the parameter avoid division, including for vertical
directions.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact.Chord
open Quartic025
set_option Elab.async false
set_option maxHeartbeats 3000000

def top4 (P : Poly) (a b : ℤ) : ℤ :=
  P.k*b^4 + P.p*a*b^3 + P.r*a^2*b^2 + P.v*a^3*b + P.a*a^4

def top3 (P : Poly) (a b : ℤ) : ℤ :=
  P.q*b^3 + P.s*a*b^2 + P.w*a^2*b + P.b*a^3

def top2 (P : Poly) (a b : ℤ) : ℤ :=
  P.u*b^2 + P.x*a*b + P.c*a^2

theorem shift_deriv (P : Poly) (t s a b : ℤ) :
    (translate (translate P t s) a b).d = (translate P (a+t) (b+s)).d ∧
    (translate (translate P t s) a b).y = (translate P (a+t) (b+s)).y := by
  unfold translate
  dsimp only
  constructor <;> ring

private theorem euler (P : Poly) (a b : ℤ) :
    4*top4 P a b + 3*top3 P a b + 2*top2 P a b =
      a*(translate P a b).d + b*(translate P a b).y - a*P.d - b*P.y := by
  unfold translate top4 top3 top2
  dsimp only
  ring

private theorem scaled (P : Poly) (x y d : ℤ) (he : P.e = 0) (hd : P.d = 0) (hy : P.y = 0) :
    d^4 * P.val x y =
      top4 P (d*x) (d*y) + d * top3 P (d*x) (d*y) + d^2 * top2 P (d*x) (d*y) := by
  rw [Poly.val,he,hd,hy]
  unfold top4 top3 top2
  ring

private theorem parametrized (P : Poly) (a b d k : ℤ)
    (h3 : top3 P a b = -2*top4 P a b) (h2 : top2 P a b = top4 P a b) :
    top4 P (k*a) (k*b) + d * top3 P (k*a) (k*b) + d^2 * top2 P (k*a) (k*b) =
      k^2 * (k-d)^2 * top4 P a b := by
  calc
    _ = k^4 * top4 P a b + d*k^3 * top3 P a b + d^2*k^2 * top2 P a b := by
      unfold top4 top3 top2
      ring
    _ = _ := by rw [h3,h2]; ring

theorem parts {P : Poly} {a b x y : ℤ}
    (he : P.e = 0) (hd : P.d = 0) (hy : P.y = 0)
    (hv : P.val a b = 0) (hd' : (translate P a b).d = 0) (hy' : (translate P a b).y = 0)
    (hw : P.val x y = 0) (ha : a ≠ 0 ∨ b ≠ 0) (hx : x ≠ 0 ∨ y ≠ 0)
    (hne : x ≠ a ∨ y ≠ b) (hxy : a*y = b*x) :
    top4 P a b = 0 ∧ top3 P a b = 0 ∧ top2 P a b = 0 := by
  have hval : top4 P a b + top3 P a b + top2 P a b = 0 := by
    have h := scaled P a b 1 he hd hy
    simpa only [hv,mul_zero,one_pow,one_mul] using h.symm
  have hdv := euler P a b
  rw [hd',hy',hd,hy,mul_zero,mul_zero,add_zero,sub_zero,sub_zero] at hdv
  have h3 : top3 P a b = -2*top4 P a b := by omega
  have h2 : top2 P a b = top4 P a b := by omega
  have aux (d k : ℤ) (hd0 : d ≠ 0) (h1 : d*x = k*a) (h2' : d*y = k*b) :
      top4 P a b = 0 := by
    have hk : k ≠ 0 := by
      intro hk
      rw [hk,zero_mul] at h1 h2'
      exact hx.elim (fun hn => hn ((mul_eq_zero.mp h1).resolve_left hd0))
        (fun hn => hn ((mul_eq_zero.mp h2').resolve_left hd0))
    have hkd : k-d ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h] at h1 h2'
      exact hne.elim (fun hn => hn (mul_left_cancel₀ hd0 h1))
        (fun hn => hn (mul_left_cancel₀ hd0 h2'))
    have h := scaled P x y d he hd hy
    rw [hw,mul_zero,h1,h2',parametrized P a b d k h3 h2] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (mul_ne_zero (pow_ne_zero _ hk) (pow_ne_zero _ hkd))
  have h4 : top4 P a b = 0 := by
    rcases ha with h|h
    · exact aux a x h (mul_comm _ _) (hxy.trans (mul_comm _ _))
    exact aux b y h (hxy.symm.trans (mul_comm _ _)) (mul_comm _ _)
  exact ⟨h4,by omega,by omega⟩

end Erdos699.Peaks.Eight.JointForm.SoloGrid.Contact.Chord
