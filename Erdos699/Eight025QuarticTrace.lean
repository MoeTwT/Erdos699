module

public import Erdos699.Eight025QuarticDivide
import Mathlib.Tactic.Ring

/-!
# The second divided difference is a product of three traces

No enumeration is required. On the three labels at X = 3, an alternating
sum removes the affine part of the quotient. After cancellation the only
remaining factors are the Vandermonde determinant and three tests for
collinearity of the label sums.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Cubic025

set_option Elab.async false
set_option maxHeartbeats 4000000

private def alt (A : Tri) (f : ℤ → ℤ) : ℤ :=
  ((A.b:ℤ)-A.c)*f A.a + ((A.c:ℤ)-A.a)*f A.b + ((A.a:ℤ)-A.b)*f A.c

private def vand (A : Tri) : ℤ :=
  ((A.a:ℤ)-A.b)*((A.a:ℤ)-A.c)*((A.b:ℤ)-A.c)

private def scalar (A T : Tri) (a b c i : ℤ) : ℤ :=
  (3-i)*a*(pair T - pair A + A.total*(A.total-T.total)) +
    ((3-i)*a*A.total+(3-i)*c+b*(T.total-A.total))*(A.total-T.total)

private theorem alt_term (A T : Tri) (a b c i : ℤ) :
    alt A (term A T a b c i) = vand A * scalar A T a b c i := by
  have hp : alt A T.P = vand A * (A.total-T.total) := by
    unfold alt vand Tri.total Tri.P
    ring
  have hy : alt A (fun y ↦ y*T.P y) =
      vand A * (pair T - pair A + A.total*(A.total-T.total)) := by
    unfold alt vand Tri.total Tri.P pair
    ring
  calc
    _ = (3-i)*a * alt A (fun y ↦ y*T.P y) +
        ((3-i)*a*A.total+(3-i)*c+b*(T.total-A.total)) * alt A T.P := by
          unfold alt term
          ring
    _ = _ := by rw [hp,hy]; unfold scalar; ring

private theorem alt_residual (A B C D : Tri) (a b c U V : ℤ) :
    alt A (residual A B C D a b c U V 3) =
      504 * (24*alt A (term A B a b c 4) - 8*alt A (term A C a b c 6) +
               3*alt A (term A D a b c 7)) := by
  unfold alt residual
  ring

private theorem scalar_trace (A B C D : Tri) :
    24 * scalar A B (alpha A B C D) (beta B C D) (gamma A B C D) 4 -
    8 * scalar A C (alpha A B C D) (beta B C D) (gamma A B C D) 6 +
    3 * scalar A D (alpha A B C D) (beta B C D) (gamma A B C D) 7 =
      2 * trace 3 4 6 A B C * trace 3 4 7 A B D * trace 3 6 7 A C D := by
  unfold scalar alpha beta gamma diff trace
  ring

theorem quotient_trace {A B C D : Tri} (ha : A.good 3)
    (hx : quotient A B C D 3 A.a = 0) (hy : quotient A B C D 3 A.b = 0)
    (hz : quotient A B C D 3 A.c = 0) :
    trace 3 4 6 A B C = 0 ∨ trace 3 4 7 A B D = 0 ∨ trace 3 6 7 A C D = 0 := by
  have h : alt A (quotient A B C D 3) = 0 := by
    unfold alt
    rw [hx,hy,hz]
    simp
  have hv : vand A ≠ 0 := by
    unfold Tri.good at ha
    unfold vand
    exact mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
  unfold quotient at h
  rw [alt_residual,alt_term,alt_term,alt_term] at h
  have h' := (mul_eq_zero.mp h).resolve_left (by decide)
  rw [mul_left_comm (24:ℤ), mul_left_comm (8:ℤ), mul_left_comm (3:ℤ),
      ← mul_sub, ← mul_add, scalar_trace] at h'
  have hh := (mul_eq_zero.mp h').resolve_left hv
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hh
  exact or_assoc.mp hh

end Erdos699.Peaks.Eight.Quartic025
