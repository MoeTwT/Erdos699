module

public import Erdos699.EightFourMinor
public import Erdos699.EightFourArchParams
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Transport the rational Hankel minor to the complex plane

The pole coordinates, all prescribed contacts, and the top coefficient of
each monic remainder are preserved. The same selection of columns works
over both fields.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Polynomial

set_option maxHeartbeats 550000

theorem complex_pole (i : Fin 4) : Rat.castHom ℂ (poles i) = (Arch.pole i : ℂ) := by
  fin_cases i <;> norm_num [poles, Arch.pole]

theorem complex_denominator (m : Fin 4 → ℕ) :
    (denominator poles m).map (Rat.castHom ℂ) =
      denominator (fun i => (Arch.pole i : ℂ)) m := by
  simp only [denominator, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
    map_X, map_C, complex_pole]

theorem complex_contact {n : ℕ} {m : Fin 4 → ℕ} {P : ℚ[X]}
    (hp : ∀ i, (X - C (poles i))^(m i) ∣ P - C (values n i)) (i : Fin 4) :
    (X - C (Arch.pole i : ℂ))^(m i) ∣ P.map (Rat.castHom ℂ) - C (values n i : ℂ) := by
  have h := Polynomial.map_dvd (Rat.castHom ℂ) (hp i)
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_sub, map_X, map_C, map_C,
    complex_pole] at h
  exact h

theorem complex_hankel (P : ℚ[X]) (m : Fin 4 → ℕ) (k : ℕ) :
    (hankel (denominator poles m) P k).map (Rat.castHom ℂ) =
      hankel (denominator (fun i => (Arch.pole i : ℂ)) m) (P.map (Rat.castHom ℂ)) k := by
  ext i j
  simp only [Matrix.map_apply, hankel, Matrix.of_apply, moment, degree_denominator]
  rw [← coeff_map, map_modByMonic _ (monic_denominator poles m), Polynomial.map_mul,
    Polynomial.map_pow, map_X, complex_denominator]

theorem complex_minor {k : ℕ} (P : ℚ[X]) (m : Fin 4 → ℕ) (e : Fin k ↪ Fin (k+2)) :
    ((hankel (denominator (fun i => (Arch.pole i : ℂ)) m)
      (P.map (Rat.castHom ℂ)) k).submatrix id e).det =
        (((hankel (denominator poles m) P k).submatrix id e).det : ℂ) := by
  rw [← complex_hankel]
  exact (RingHom.map_det_submatrix (Rat.castHom ℂ) _ _ _).symm

theorem complex_minor_norm {k : ℕ} (P : ℚ[X]) (m : Fin 4 → ℕ) (e : Fin k ↪ Fin (k+2)) :
    ‖((hankel (denominator (fun i => (Arch.pole i : ℂ)) m)
      (P.map (Rat.castHom ℂ)) k).submatrix id e).det‖ =
        |(((hankel (denominator poles m) P k).submatrix id e).det : ℝ)| := by
  rw [complex_minor, Complex.norm_ratCast]

theorem complex_transfer {n k : ℕ} {m : Fin 4 → ℕ} {P : ℚ[X]}
    (hp : ∀ i, (X - C (poles i))^(m i) ∣ P - C (values n i)) (e : Fin k ↪ Fin (k+2)) :
    (∀ i, (X - C (Arch.pole i : ℂ))^(m i) ∣ P.map (Rat.castHom ℂ) - C (values n i : ℂ)) ∧
    (denominator poles m).map (Rat.castHom ℂ) =
      denominator (fun i => (Arch.pole i : ℂ)) m ∧
    ((hankel (denominator (fun i => (Arch.pole i : ℂ)) m)
      (P.map (Rat.castHom ℂ)) k).submatrix id e).det =
        (((hankel (denominator poles m) P k).submatrix id e).det : ℂ) :=
  ⟨complex_contact hp, complex_denominator m, complex_minor P m e⟩

end Erdos699.Peaks.Eight.FourPoint
