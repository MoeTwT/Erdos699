module

public import Erdos699.Eight025CubicPattern
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-!
# Detecting a line component

On a line through one root of each of the first two triples the
restriction of the cubic is (X−t)(X−u) times an affine polynomial.
Two further roots make the restriction vanish identically.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025

set_option Elab.async false
set_option maxHeartbeats 5000000

def Tri.Q (A : Tri) (Y Z : ℤ) : ℤ :=
  (Y-A.b)*(Y-A.c) + (Z-A.a)*(Y-A.c) + (Z-A.a)*(Z-A.b)

private theorem diff (A : Tri) (Y Z : ℤ) : A.P Y - A.P Z = (Y-Z)*A.Q Y Z := by
  unfold Tri.P Tri.Q
  ring

theorem Tri.at_hit {A : Tri} {x : ℤ} (h : A.hit x) : A.P x = 0 := by
  rcases h with rfl | rfl | rfl <;> simp [Tri.P]

variable {t u v s r z : ℤ} {A B : Tri} {c : Coeff}

private def along (t u : ℤ) (A B : Tri) (c : Coeff) (r z X : ℤ) : ℤ :=
  c.K*r*(B.Q (r*X+z) (r*u+z)-A.Q (r*X+z) (r*t+z)) +
    c.L + c.M*X + c.R*(r*X+z)

private theorem restrict_line (ht : A.hit (r*t+z)) (hu : B.hit (r*u+z)) (X : ℤ) :
    eval t u A B c X (r*X+z) = D t u X * along t u A B c r z X := by
  have ha := diff A (r*X+z) (r*t+z)
  have hb := diff B (r*X+z) (r*u+z)
  rw [Tri.at_hit ht,sub_zero] at ha
  rw [Tri.at_hit hu,sub_zero] at hb
  unfold eval H along D
  rw [ha,hb]
  ring

private theorem reduced (ht : A.hit (r*t+z)) (hu : B.hit (r*u+z))
    (hst : s ≠ t) (hsu : s ≠ u) (he : eval t u A B c s (r*s+z) = 0) :
    along t u A B c r z s = 0 := by
  rw [restrict_line ht hu] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (sub_ne_zero.mpr hst) (sub_ne_zero.mpr hsu))

theorem line_component (ht : A.hit (r*t+z)) (hu : B.hit (r*u+z))
    (hst : s ≠ t) (hsu : s ≠ u) (hvt : v ≠ t) (hvu : v ≠ u) (hvs : v ≠ s)
    (hs : eval t u A B c s (r*s+z) = 0) (hv : eval t u A B c v (r*v+z) = 0)
    (X : ℤ) : eval t u A B c X (r*X+z) = 0 := by
  have eq : (v-s) * along t u A B c r z X =
      (v-X)*along t u A B c r z s + (X-s)*along t u A B c r z v := by
    unfold along Tri.Q
    ring
  rw [reduced ht hu hst hsu hs, reduced ht hu hvt hvu hv, mul_zero, mul_zero, add_zero] at eq
  rw [restrict_line ht hu, (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hvs), mul_zero]

private def quotient (t u : ℤ) (A B : Tri) (c : Coeff) (X Y Z : ℤ) : ℤ :=
  c.K*((u-X)*A.Q Y Z + (X-t)*B.Q Y Z) + D t u X * c.R

private theorem quotient_zero {X Y Z : ℤ} (hne : Y ≠ Z)
    (hy : eval t u A B c X Y = 0) (hz : eval t u A B c X Z = 0) :
    quotient t u A B c X Y Z = 0 := by
  have h : (Y-Z)*quotient t u A B c X Y Z =
      eval t u A B c X Y - eval t u A B c X Z := by
    have ha := sub_eq_iff_eq_add.mp (diff A Y Z)
    have hb := sub_eq_iff_eq_add.mp (diff B Y Z)
    unfold quotient eval H
    rw [ha,hb]
    ring
  rw [hy,hz,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

theorem derivative_dvd {n j t' x : ℕ} (ht : t' ≤ n) (hx : x ≤ j)
    (hline : r*(t' : ℤ)+z = x) (hne : (j : ℤ) ≠ r*n+z)
    (hn : eval t' u A B c n j = 0) (hz : eval t' u A B c n (r*n+z) = 0) :
    ((Nat.gcd (n-t') (j-x) : ℕ) : ℤ) ∣ c.K*((u-t')*A.Q x x) := by
  let d : ℤ := Nat.gcd (n-t') (j-x)
  have hN : (n : ℤ) ≡ t' [ZMOD d] := by
    symm
    rw [Int.modEq_iff_dvd, ← Int.ofNat_sub ht]
    unfold d
    exact_mod_cast Nat.gcd_dvd_left (n-t') (j-x)
  have hJ : (j : ℤ) ≡ x [ZMOD d] := by
    symm
    rw [Int.modEq_iff_dvd, ← Int.ofNat_sub hx]
    unfold d
    exact_mod_cast Nat.gcd_dvd_right (n-t') (j-x)
  have same (y : ℤ) : y ≡ y [ZMOD d] := Int.ModEq.refl _
  have hZ : r*n+z ≡ x [ZMOD d] := by
    rw [← hline]
    exact ((same _).mul hN).add (same _)
  have hQ (T : Tri) : T.Q j (r*n+z) ≡ T.Q x x [ZMOD d] :=
    (((hJ.sub (same _)).mul (hJ.sub (same _))).add
      ((hZ.sub (same _)).mul (hJ.sub (same _)))).add ((hZ.sub (same _)).mul (hZ.sub (same _)))
  have hm : quotient t' u A B c n j (r*n+z) ≡ quotient t' u A B c t' x x [ZMOD d] :=
    ((same _).mul ((((same _).sub hN).mul (hQ A)).add
      ((hN.sub (same _)).mul (hQ B)))).add
        (((hN.sub (same _)).mul (hN.sub (same _))).mul (same _))
  rw [quotient_zero hne hn hz] at hm
  simpa only [quotient, D, sub_self, zero_mul, add_zero, sub_zero] using Int.modEq_iff_dvd.mp hm

end Erdos699.Peaks.Eight.Cubic025
