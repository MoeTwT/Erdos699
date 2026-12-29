module

public import Erdos699.Eight025CubicRoots
import Mathlib.Tactic.Ring

/-!
# Eliminating the cubic coefficients

On a third row with three distinct roots, the sum of the roots is
affine in the row number. The origin and two roots on that third row
then determine the three coefficients of the affine correction.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025

set_option Elab.async false
set_option maxHeartbeats 7000000

def Tri.total (A : Tri) : ℤ := A.a + A.b + A.c

def trace (t u v : ℤ) (A B C : Tri) : ℤ :=
  (u-t)*C.total - ((u-v)*A.total + (v-t)*B.total)

def test (t u v : ℤ) (A B C : Tri) (X Y : ℤ) : ℤ :=
  let i : ℤ := C.a
  let j : ℤ := C.b
  let h := H t u A B
  let d := D t u
  d v*(j-i)*v*d 0*h X Y -
    d X * (d v*(j-i)*(v-X)*h 0 0 +
      d 0*((j*X-v*Y)*h v i + (v*Y-i*X)*h v j))

variable {t u v : ℤ} {A B C : Tri} {c : Coeff}

theorem test_zero {X Y : ℤ} (hk : c.K ≠ 0)
    (ho : eval t u A B c 0 0 = 0)
    (hi : eval t u A B c v C.a = 0) (hj : eval t u A B c v C.b = 0)
    (hp : eval t u A B c X Y = 0) : test t u v A B C X Y = 0 := by
  have eq : c.K * test t u v A B C X Y =
      D t u v*(C.b-C.a)*v*D t u 0 * eval t u A B c X Y -
      D t u X * (D t u v*(C.b-C.a)*(v-X)*eval t u A B c 0 0 +
        D t u 0*((C.b*X-v*Y)*eval t u A B c v C.a +
          (v*Y-C.a*X)*eval t u A B c v C.b)) := by
    unfold test eval
    dsimp only
    ring
  rw [ho, hi, hj, hp] at eq
  simp only [mul_zero,add_zero,sub_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left hk

private theorem diff2 (A C : Tri) :
    ((C.b:ℤ)-C.a)*A.P C.c - ((C.c:ℤ)-C.a)*A.P C.b + ((C.c:ℤ)-C.b)*A.P C.a =
    ((C.b:ℤ)-C.a)*(C.c-C.a)*(C.c-C.b)*(C.total-A.total) := by
  unfold Tri.P Tri.total
  ring

theorem trace_zero (hk : c.K ≠ 0) (hab : C.a < C.b) (hbc : C.b < C.c)
    (hi : eval t u A B c v C.a = 0) (hj : eval t u A B c v C.b = 0)
    (hl : eval t u A B c v C.c = 0) : trace t u v A B C = 0 := by
  have h1 : ((C.b:ℤ)-C.a) ≠ 0 := by omega
  have h2 : ((C.c:ℤ)-C.a) ≠ 0 := by omega
  have h3 : ((C.c:ℤ)-C.b) ≠ 0 := by omega
  have eq : ((C.b:ℤ)-C.a)*eval t u A B c v C.c -
      ((C.c:ℤ)-C.a)*eval t u A B c v C.b + ((C.c:ℤ)-C.b)*eval t u A B c v C.a =
      (c.K * (((C.b:ℤ)-C.a)*(C.c-C.a)*(C.c-C.b))) * trace t u v A B C := by
    calc
      _ = c.K*((u-v)*(((C.b:ℤ)-C.a)*A.P C.c - ((C.c:ℤ)-C.a)*A.P C.b +
            ((C.c:ℤ)-C.b)*A.P C.a) +
          (v-t)*(((C.b:ℤ)-C.a)*B.P C.c - ((C.c:ℤ)-C.a)*B.P C.b +
            ((C.c:ℤ)-C.b)*B.P C.a)) := by unfold eval H; ring
      _ = _ := by rw [diff2 A C,diff2 B C]; unfold trace; ring
  rw [hi,hj,hl] at eq
  simp only [mul_zero,add_zero,sub_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left
    (mul_ne_zero hk (mul_ne_zero (mul_ne_zero h1 h2) h3))

end Erdos699.Peaks.Eight.Cubic025
