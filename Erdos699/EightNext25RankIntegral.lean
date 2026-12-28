module

public import Erdos699.EightFourLift
import Mathlib.Algebra.Ring.GeomSum

/-!
# Scaled interpolation over the integers

Each block vanishes to the prescribed orders at the other points and has
value L^S at its own point. Taking the difference of two S-th powers
raises the order of contact there without losing the other zeros.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Polynomial

set_option maxHeartbeats 1000000

/-- Interpolate four integer constants to arbitrary orders after clearing
the denominators by a power of a common multiple L of the distances. -/
theorem scaled_interpolant_of_dvd (L : ℤ) (t c : Fin 4 → ℤ) (m : Fin 4 → ℕ)
    (hd : ∀ i j, i ≠ j → t i - t j ∣ L) :
    ∃ N : ℤ[X], ∀ i, (X - C (t i)) ^ m i ∣
      N - C ((L ^ (∑ a, m a)) ^ (∑ a, m a) * c i) := by
  let S := ∑ a, m a
  let g (i j : Fin 4) : ℤ[X] :=
    if i = j then C L else C (L / (t i - t j)) * (X - C (t j))
  let B (i : Fin 4) := ∏ j, g i j ^ m j
  let P : ℤ[X] := C (L ^ S)
  let E (i : Fin 4) := P ^ S - (P - B i) ^ S
  have heval (i j : Fin 4) : (g i j).eval (t i) = L := by
    by_cases h : i = j
    · simp [g, h]
    simp only [g, h, ite_false, eval_mul, eval_C, eval_sub, eval_X]
    exact Int.ediv_mul_cancel (hd i j h)
  have hroot (i : Fin 4) : X - C (t i) ∣ P - B i := by
    apply dvd_iff_isRoot.mpr
    simp only [IsRoot, P, B, eval_sub, eval_C, eval_prod, eval_pow, heval,
      Finset.prod_pow_eq_pow_sum, S, sub_self]
  have hdiag (i : Fin 4) : (X - C (t i)) ^ m i ∣ E i - P ^ S := by
    have hle : m i ≤ S :=
      Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold E
    rw [sub_right_comm, sub_self, zero_sub]
    exact dvd_neg.mpr (pow_dvd_pow_of_dvd_of_le (hroot i) hle)
  have hoff (i j : Fin 4) (h : i ≠ j) : (X - C (t i)) ^ m i ∣ E j := by
    have hg : X - C (t i) ∣ g j i := by
      simp only [g, h.symm, ite_false]
      exact dvd_mul_left _ _
    have hb : (X - C (t i)) ^ m i ∣ B j :=
      (pow_dvd_pow_of_dvd hg (m i)).trans
        (Finset.dvd_prod_of_mem (fun r => g j r ^ m r) (Finset.mem_univ i))
    apply hb.trans
    simpa only [sub_sub_cancel] using sub_dvd_pow_sub_pow P (P - B j) S
  refine ⟨∑ j, E j * C (c j), fun i => ?_⟩
  have hsum : (∑ j : Fin 4, if i = j then P ^ S * C (c i) else 0) =
      C ((L ^ S) ^ S * c i) := by
    simp [P, map_mul, map_pow]
  change (X - C (t i)) ^ m i ∣ (∑ j, E j * C (c j)) - C ((L ^ S) ^ S * c i)
  rw [← hsum, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, ← sub_mul]
    exact dvd_mul_of_dvd_left (hdiag i) _
  rw [ite_eq_right h, sub_zero]
  exact dvd_mul_of_dvd_left (hoff i j h) _

/-- Contact at the same nodes identifies the entire matrix after multiplying
the rational data by a common integer. The interpolants may have any degree. -/
theorem scaled_hankel_of_contact {m : Fin 4 → ℕ} {N : ℤ[X]} {P : ℚ[X]}
    {t v : Fin 4 → ℤ} {u c : Fin 4 → ℚ} {L : ℤ}
    (ht : Function.Injective u) (htu : ∀ i, (t i : ℚ) = u i)
    (hvc : ∀ i, (v i : ℚ) = c i)
    (hn : ∀ i, (X - C (t i))^(m i) ∣ N - C (L * v i))
    (hp : ∀ i, (X - C (u i))^(m i) ∣ P - C (c i)) (k : ℕ) :
    (integralHankel t m N k).map (Int.castRingHom ℚ) =
      (L : ℚ) • hankel (denominator u m) P k := by
  let φ := Int.castRingHom ℚ
  let z : ℚ := L
  let D := denominator u m
  have heq : φ ∘ t = u := funext htu
  have hc : φ ∘ (fun i => L * v i) = fun i => z * c i := by
    funext i
    simp [φ, z, hvc]
  have hv : D ∣ N.map φ - C z * P := by
    have hi := contact_map (c:=fun i => L * v i) φ hn
    rw [heq, hc] at hi
    refine Finset.prod_dvd_of_coprime
      (fun a _ b _ h => (pairwise_coprime_X_sub_C ht h).pow) (fun i _ => ?_)
    have h := hi i
    rw [map_mul] at h
    rw [show N.map φ - C z * P = N.map φ - C z * C (c i) -
      C z * (P - C (c i)) by rw [mul_sub, sub_sub_sub_cancel_right]]
    exact dvd_sub h ((hp i).mul_left _)
  rw [integral_map, heq]
  ext i j
  change moment D (N.map φ) (i.val+j.val) = z * moment D P (i.val+j.val)
  have he : D ∣ X^(i.val+j.val) * N.map φ - X^(i.val+j.val) * (C z * P) := by
    rw [← mul_sub]
    exact hv.mul_left _
  rw [moment, moment, modByMonic_eq_of_dvd_sub (monic_denominator u m) he,
    mul_left_comm _ (C z), ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul, coeff_C_mul]

end Erdos699.Peaks.Eight.FourPoint
