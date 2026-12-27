module

public import Erdos699.EightFourMoment
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Divisibility from successive monic row relations

After reduction, r relations have different last nonzero entries.
Lift them to a lower triangular matrix with ones on the diagonal.
Each of the r transformed rows supplies a full factor in the determinant.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Matrix Polynomial Finset
variable {R K : Type*} [CommRing R] [Field K]
set_option maxHeartbeats 1800000

theorem rows_dvd {k : ℕ} (A : Matrix (Fin k) (Fin k) R)
    (p : R) (s : Finset (Fin k)) (h : ∀ i ∈ s, ∀ j, p ∣ A i j) :
    p^s.card ∣ A.det := by
  rw [← det_transpose, det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  refine dvd_trans ?_ (prod_dvd_prod_of_subset s univ (fun i => A i (σ i)) (subset_univ _))
  rw [← Finset.prod_const]
  exact prod_dvd_prod_of_dvd _ _ (fun i hi => h i hi _)

theorem det_of_relations {k : ℕ} (A : Matrix (Fin k) (Fin k) R)
    (p : R) (φ : R →+* K) (hs : Function.Surjective φ) (hp : ∀ x, φ x = 0 → p ∣ x)
    (s : Finset (Fin k)) (v : Fin k → Fin k → K)
    (ht : ∀ i ∈ s, ∀ l, i < l → v i l = 0)
    (hu : ∀ i ∈ s, v i i = 1)
    (hz : ∀ i ∈ s, ∀ j, ∑ l, v i l * φ (A l j) = 0) :
    p^s.card ∣ A.det := by
  classical
  choose lift hl using hs
  let B : Matrix (Fin k) (Fin k) R := Matrix.of fun i l =>
    if i = l then 1 else if i ∈ s ∧ l < i then lift (v i l) else 0
  have htri : B.IsLowerTriangular := by
    intro i l h
    change i < l at h
    simp [B, ne_of_lt h, not_lt_of_ge h.le]
  have hdet : B.det = 1 := by
    rw [det_of_isLowerTriangular B htri]
    simp [B]
  have hb (i : Fin k) (hi : i ∈ s) (l : Fin k) : φ (B i l) = v i l := by
    rcases lt_trichotomy i l with h|h|h
    · simp [B, ne_of_lt h, not_lt_of_ge h.le, ht i hi l h]
    · subst l
      simp [B, hu i hi]
    · simp [B, (ne_of_lt h).symm, hi, h, hl]
  rw [← one_mul A.det, ← hdet, ← det_mul]
  refine rows_dvd _ _ _ fun i hi j => hp _ ?_
  rw [Matrix.mul_apply, map_sum]
  simp only [map_mul, hb i hi]
  exact hz i hi j

theorem det_of_shifts {k r : ℕ} (A : Matrix (Fin k) (Fin k) R)
    (p : R) (φ : R →+* K) (hs : Function.Surjective φ) (hp : ∀ x, φ x = 0 → p ∣ x)
    (Q : K[X]) (hq : Q.Monic) (hd : Q.natDegree + r ≤ k)
    (hz : ∀ t < r, ∀ j, ∑ l : Fin k, (X^t * Q).coeff l.val * φ (A l j) = 0) :
    p^r ∣ A.det := by
  let e : Fin r ↪ Fin k :=
    ⟨fun t => ⟨Q.natDegree + t.val, by omega⟩, fun i j h => by
      apply Fin.ext
      exact Nat.add_left_cancel (congrArg Fin.val h)⟩
  let s := univ.map e
  let P (i : Fin k) := X^(i.val - Q.natDegree) * Q
  have hdeg (i : Fin k) (hi : i ∈ s) : (P i).natDegree = i.val := by
    obtain ⟨t,_,rfl⟩ := mem_map.mp hi
    change (X^(Q.natDegree + t.val - Q.natDegree) * Q).natDegree = Q.natDegree + t.val
    rw [natDegree_X_pow_mul _ hq.ne_zero]
    omega
  have hr : s.card = r := by simp [s]
  have h : p^s.card ∣ A.det := by
    refine det_of_relations A p φ hs hp s (fun i l => (P i).coeff l.val) ?_ ?_ ?_
    · intro i hi l hil
      exact coeff_eq_zero_of_natDegree_lt ((hdeg i hi).trans_lt hil)
    · intro i hi
      have hmon : (P i).Monic := (monic_X_pow _).mul hq
      rw [← hdeg i hi]
      exact hmon
    · intro i hi j
      obtain ⟨t,_,rfl⟩ := mem_map.mp hi
      have he : (e t).val - Q.natDegree = t.val := Nat.add_sub_cancel_left _ _
      simp only [P, he]
      exact hz _ t.isLt j
  rwa [hr] at h

end Erdos699.Peaks.Eight.FourPoint
