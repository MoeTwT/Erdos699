module

public import Erdos699.EightFourLocalBasis
public import Erdos699.EightFourMoment
import Mathlib.Tactic.Ring

/-!
# Local determinant bounds for the rational Hankel matrix

The hypotheses concern only the top coefficient of a remainder for the
products X^u (X − 7)^v. Both estimates apply to any fixed nonzero minor.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Local
open Polynomial
set_option maxHeartbeats 1200000

/-- The moment functional on arbitrary polynomials. -/
def atInfinity (D P : ℚ[X]) : ℚ[X] →ₗ[ℚ] ℚ where
  toFun Q := ((Q*P) %ₘ D).coeff (D.natDegree-1)
  map_add' Q R := by
    rw [add_mul, ← modByMonicHom_apply, map_add, coeff_add]
    rfl
  map_smul' a Q := by
    rw [smul_mul_assoc, smul_modByMonic, smul_eq_C_mul, coeff_C_mul]
    rfl

theorem atInfinity_apply (D P Q : ℚ[X]) :
    atInfinity D P Q = ((Q*P) %ₘ D).coeff (D.natDegree-1) := rfl

variable {D P : ℚ[X]} {p k : ℕ} {col : Fin k ↪ Fin (k+2)}

theorem hankel_minor [Fact p.Prime] {a b : ℤ} {e f : ℕ}
    (h : ∀ u v : ℕ, Bound p (min (a + (e:ℤ)*u) (b + (f:ℤ)*v))
      (atInfinity D P (X^u * (X-C 7)^v)))
    (hn : ((hankel D P k).submatrix id col).det ≠ 0) :
    ∃ u v : ℕ, u+v=k ∧ (u:ℤ)*a + (e:ℤ)*u*((u:ℤ)-1) + (v:ℤ)*b + (f:ℤ)*v*((v:ℤ)-1) ≤
      padicValRat p ((hankel D P k).submatrix id col).det := by
  have he : (Matrix.of fun i j : Fin k => atInfinity D P (X^i.val * X^(col j).val)) =
      (hankel D P k).submatrix id col := by
    ext i j
    rw [Matrix.of_apply, ← pow_add]
    rfl
  rw [← he] at hn ⊢
  exact local_minor (atInfinity D P) h Fin.val (fun j => (col j).val) hn

/-- The clusters {0,8} and {7,9} have depths three and one at two.
Here s and t are their total multiplicities and A is the exponent at n − 2. -/
theorem hankel_two {A s t : ℕ}
    (h : ∀ u v : ℕ, Bound 2 (min ((A:ℤ) + 3*(1-(s:ℤ)+u)) (1-(t:ℤ)+v))
      (atInfinity D P (X^u * (X-C 7)^v)))
    (hn : ((hankel D P k).submatrix id col).det ≠ 0) :
    ∃ u v : ℕ, u+v=k ∧ (u:ℤ)*A + 3*u*((u:ℤ)-s) + (v:ℤ)*((v:ℤ)-t) ≤
      padicValRat 2 ((hankel D P k).submatrix id col).det := by
  have he (u v : ℕ) : Bound 2
      (min ((A:ℤ) + 3*(1-(s:ℤ)) + ((3:ℕ):ℤ)*u) (1-(t:ℤ)+((1:ℕ):ℤ)*v))
      (atInfinity D P (X^u * (X-C 7)^v)) := by
    simpa only [Nat.cast_ofNat, Nat.cast_one, one_mul, mul_add, add_assoc] using h u v
  obtain ⟨u,v,hk,hv⟩ := hankel_minor he hn
  refine ⟨u,v,hk,le_trans (le_of_eq ?_) hv⟩
  push_cast
  ring

/-- A single cluster of depth e, with integral contributions from the other poles.
Use (p,e) = (3,2) or (7,1). -/
theorem hankel_single [Fact p.Prime] {e A s : ℕ}
    (h : ∀ u v : ℕ, Bound p (min ((A:ℤ) + (e:ℤ)*(1-(s:ℤ)+u)) 0)
      (atInfinity D P (X^u * (X-C 7)^v)))
    (hn : ((hankel D P k).submatrix id col).det ≠ 0) :
    ∃ u : ℕ, u ≤ k ∧ (u:ℤ)*A + (e:ℤ)*u*((u:ℤ)-s) ≤
      padicValRat p ((hankel D P k).submatrix id col).det := by
  have he (u v : ℕ) : Bound p
      (min ((A:ℤ) + (e:ℤ)*(1-(s:ℤ)) + (e:ℤ)*u) (0+((0:ℕ):ℤ)*v))
      (atInfinity D P (X^u * (X-C 7)^v)) := by
    simpa only [Nat.cast_zero, zero_mul, zero_add, mul_add, add_assoc] using h u v
  obtain ⟨u,v,hk,hv⟩ := hankel_minor he hn
  refine ⟨u,by omega,le_trans (le_of_eq ?_) hv⟩
  push_cast
  ring

end Erdos699.Peaks.Eight.FourPoint.Local
