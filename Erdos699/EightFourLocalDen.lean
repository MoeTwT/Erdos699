module

public import Erdos699.EightFourRational
import all Erdos699.EightFourRational
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Denominator support for a fixed rational Hankel minor

The auxiliary scale from integral interpolation is a power of 504.
In particular the minor has no denominator contribution at five.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Local
open Polynomial Finset Real
set_option maxHeartbeats 1400000

private theorem supported {m : Fin 4 → ℕ} {k : ℕ} {q : ℚ} {a : ℤ}
    (he : (a:ℚ) = (scale m:ℚ)^k * q) : q.den.primeFactors ⊆ {2,3,7} := by
  have hs : (scale m : ℚ)^k ≠ 0 := by unfold scale; positivity
  have hq : q = Rat.divInt a (scale m ^ k) := by
    rw [Rat.divInt_eq_div, Int.cast_pow, eq_div_iff hs, he, mul_comm]
  have hd : (q.den:ℤ) ∣ scale m ^ k := by rw [hq]; exact Rat.den_dvd _ _
  let S := ∑ a, m a
  have hdn : q.den ∣ (((504:ℕ)^S)^S)^k := by
    unfold scale at hd
    exact_mod_cast hd
  intro p hp
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have h504 : p ∣ 504 := hpr.dvd_of_dvd_pow (hpr.dvd_of_dvd_pow (hpr.dvd_of_dvd_pow (hpd.trans hdn)))
  rw [← show (504:ℕ).primeFactors = {2,3,7} by decide +kernel]
  exact Nat.mem_primeFactors.mpr ⟨hpr,h504,by decide⟩

theorem denominator_support {n k : ℕ} {m : Fin 4 → ℕ} {P : ℚ[X]}
    (hp : ∀ i, (X - C (poles i))^(m i) ∣ P - C (values n i)) (col : Fin k ↪ Fin (k+2)) :
    ((hankel (denominator poles m) P k).submatrix id col).det.den.primeFactors ⊆ {2,3,7} := by
  have hd : ∀ i j, i ≠ j → nodes i - nodes j ∣ (504:ℤ) := by decide +kernel
  obtain ⟨N,hN⟩ := scaled_interpolant nodes (data n) m hd
  refine supported (m:=m) (k:=k) (a:=((integralHankel nodes m N k).submatrix id col).det) ?_
  change Int.castRingHom ℚ ((integralHankel nodes m N k).submatrix id col).det = _
  rw [RingHom.map_det_submatrix, scaled_moments (m:=m) (n:=n) hN hp]
  change ((scale m:ℚ) • (hankel (denominator poles m) P k).submatrix id col).det = _
  rw [Matrix.det_smul, Fintype.card_fin]

theorem log_den {q : ℚ} (hs : q.den.primeFactors ⊆ {2,3,7}) :
    log (q.den:ℝ) = (q.den.factorization 2:ℝ)*log 2 +
      (q.den.factorization 3:ℝ)*log 3 + (q.den.factorization 7:ℝ)*log 7 := by
  have he : q.den = ∏ p ∈ ({2,3,7} : Finset ℕ), p^q.den.factorization p := by
    refine (Nat.prod_primeFactors_pow_factorization q.den_ne_zero).trans (prod_subset hs ?_)
    intro p _ h
    rw [← Nat.support_factorization] at h
    rw [Finsupp.notMem_support_iff.mp h, pow_zero]
  have hc : (q.den:ℝ) = 2^q.den.factorization 2 * (3^q.den.factorization 3 * 7^q.den.factorization 7) := by
    simp only [prod_insert (by decide : (2:ℕ) ∉ ({3,7}:Finset ℕ)),
      prod_insert (by decide : (3:ℕ) ∉ ({7}:Finset ℕ)), prod_singleton] at he
    exact_mod_cast he
  rw [hc, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, add_assoc]

end Erdos699.Peaks.Eight.FourPoint.Local
