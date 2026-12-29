module

public import Erdos699.EightQuintBasic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.Preorder.Finite

/-! # Integral prime factors and translation at a grid point -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial

set_option Elab.async false

/-- A vanishing, nonzero polynomial has a vanishing prime divisor. -/
theorem prime_at_root (p : Fin 2 → ℤ) {F : Biv} (hf : F ≠ 0) (hz : eval p F = 0) :
    ∃ A : Biv, Prime A ∧ A ∣ F ∧ eval p A = 0 := by
  induction F using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hf rfl).elim
  | h₂ F hu => exact ((hu.map (eval p)).ne_zero hz).elim
  | h₃ F A hF hA ih =>
    rw [map_mul, mul_eq_zero] at hz
    rcases hz with ha | ha
    · exact ⟨A, hA, dvd_mul_right _ _, ha⟩
    obtain ⟨B, hb, hbf, hbz⟩ := ih hF ha
    exact ⟨B, hb, hbf.trans (dvd_mul_left _ _), hbz⟩

/-- Shift the grid point to the origin over the integers. -/
def shiftAt (p : Fin 2 → ℤ) : Biv ≃ₐ[ℤ] Biv :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + C (p i)) (aeval fun i => X i - C (p i))
    (by ext i; simp) (by ext i; simp)

theorem shiftAt_constant (p : Fin 2 → ℤ) (A : Biv) :
    (shiftAt p A).coeff 0 = eval p A := by
  have he : constantCoeff.comp (shiftAt p : Biv →+* Biv) = eval p := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change constantCoeff (aeval (fun i => X i + C (p i)) (C z)) = _
      simp
    · intro i
      change constantCoeff (aeval (fun i => X i + C (p i)) (X i)) = _
      simp
  exact DFunLike.congr_fun he A

/-- For a minimal exponent of the cofactor, the convolution has only one term. -/
private theorem coeff_minimal (A B : Biv) (hB : B ≠ 0) :
    ∃ d, B.coeff d ≠ 0 ∧ (A * B).coeff d = A.coeff 0 * B.coeff d := by
  have hs : B.support.Nonempty :=
    Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hB)
  obtain ⟨d, hd, hm⟩ := Finset.exists_minimal hs
  refine ⟨d, mem_support_iff.mp hd, ?_⟩
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single_of_mem (0, d)
    (Finset.mem_antidiagonal.mpr (zero_add d))]
  rintro ⟨i, j⟩ hij hne
  change A.coeff i * B.coeff j = 0
  by_cases hj : j ∈ B.support
  · have he : i + j = d := Finset.mem_antidiagonal.mp hij
    have hjd : j ≤ d := he ▸ le_add_self
    have hj' := le_antisymm hjd (hm hj hjd)
    subst j
    have hi : i = 0 := add_right_cancel (he.trans (zero_add d).symm)
    exact (hne (by rw [hi])).elim
  · rw [notMem_support_iff.mp hj, mul_zero]

/-- Any common bound for the translated coefficients bounds every integral
factor at that point, including when the cofactor also vanishes there. -/
theorem factor_eval_le {A F : Biv} (hf : F ≠ 0) (had : A ∣ F)
    (p : Fin 2 → ℤ) {k : ℕ} (hb : ∀ d, ((shiftAt p F).coeff d).natAbs ≤ k) :
    (eval p A).natAbs ≤ k := by
  obtain ⟨B, rfl⟩ := had
  have hB : shiftAt p B ≠ 0 := (map_ne_zero_iff _ (shiftAt p).injective).mpr
    (right_ne_zero_of_mul hf)
  obtain ⟨d, hd, he⟩ := coeff_minimal (shiftAt p A) (shiftAt p B) hB
  specialize hb d
  rw [map_mul, he, shiftAt_constant, Int.natAbs_mul] at hb
  exact (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hd)).trans hb

end Erdos699.Peaks.Eight.Quint
