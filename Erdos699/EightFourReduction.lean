module

public import Erdos699.EightFourDet
import all Erdos699.EightFourMoment
import Mathlib.Tactic.Ring

/-!
# Small modular remainders force powers in every maximal minor

The entries may all be multiplied by one common factor before
lifting. There is no assumption on this factor being nonzero.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Polynomial
variable {R K : Type*} [CommRing R] [Field K]
set_option maxHeartbeats 1200000

private theorem vanish_shift {D N Q T : K[X]} {k r : ℕ}
    (hd : D.Monic) (hv : D ∣ Q*N-T) (hl : T.natDegree + r + k + 2 ≤ D.natDegree)
    {t : ℕ} (ht : t < r) (j : Fin (k+2)) :
    moment D (X^t * Q * N) j.val = 0 := by
  have he : D ∣ X^j.val * (X^t * Q * N) - X^(j.val+t) * T := by
    rw [mul_assoc (X^t), ← mul_assoc, ← pow_add, ← mul_sub]
    exact dvd_mul_of_dvd_right hv _
  have hdeg : (X^(j.val+t) * T).natDegree < D.natDegree - 1 := by
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X_pow]
    omega
  rw [moment, modByMonic_eq_of_dvd_sub hd he,
    (modByMonic_eq_self_iff hd).mpr (degree_lt_degree (by omega : (X^(j.val+t) * T).natDegree < D.natDegree))]
  exact coeff_eq_zero_of_natDegree_lt hdeg

theorem reduction_dvd {k r : ℕ} (A : Matrix (Fin k) (Fin k) R)
    (p : R) (φ : R →+* K) (hs : Function.Surjective φ) (hp : ∀ x, φ x = 0 → p ∣ x)
    {D N Q T : K[X]} (hd : D.Monic) (hq : Q.Monic) (hv : D ∣ Q*N-T)
    (hdeg : Q.natDegree + r ≤ k) (hl : T.natDegree + r + k + 2 ≤ D.natDegree)
    (e : Fin k → Fin (k+2)) (z : K)
    (ha : ∀ i j, φ (A i j) = z * hankel D N k i (e j)) :
    p^r ∣ A.det := by
  classical
  refine det_of_shifts A p φ hs hp Q hq hdeg ?_
  intro t ht j
  have hk : 0 < k := by omega
  have hw := vanish_shift hd hv hl ht (e j)
  have hdP : (X^t * Q).natDegree < k := by
    rw [natDegree_X_pow_mul _ hq.ne_zero]
    omega
  let v : Fin k → K := fun i => (X^t * Q).coeff i.val
  have he : ofFn k v = X^t * Q := by
    ext b
    by_cases hb : b < k
    · rw [ofFn_coeff_eq_val_of_lt v hb]
    rw [ofFn_coeff_eq_zero_of_ge _ (by omega : k ≤ b), coeff_eq_zero_of_natDegree_lt (by omega : (X^t * Q).natDegree < b)]
  rw [← he, row_sum hk] at hw
  simp only [ha, hankel, Matrix.of_apply]
  simp_rw [mul_left_comm _ z]
  rw [← Finset.mul_sum]
  exact mul_eq_zero_of_right z hw

end Erdos699.Peaks.Eight.FourPoint
