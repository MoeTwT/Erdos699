module

public import Erdos699.EightQuintFactorCore
public import Erdos699.EightQuintIndices
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Grid height and degree of a prime divisor of a small quintic -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial

set_option Elab.async false
set_option exponentiation.threshold 2500

/-- Each multiplication by a translated variable at most octuples the
uniform bound for individual coefficients. -/
private theorem shift_power_le (P : Biv) (i : Fin 2) {z : ℤ} (hz : z.natAbs ≤ 7)
    {H : ℕ} (hP : ∀ d, (P.coeff d).natAbs ≤ H) (k : ℕ) :
    ∀ d, ((P * (X i + C z) ^ k).coeff d).natAbs ≤ H * 8^k := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    intro d
    rw [pow_succ, ← mul_assoc, mul_add, mul_comm _ (C z), AddMonoidAlgebra.coeff_add,
      add_apply, coeff_mul_X', coeff_C_mul]
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, pow_succ, ← Nat.mul_assoc]
    have hb := Nat.mul_le_mul hz (ih d)
    split
    · have := ih (d - Finsupp.single i 1)
      omega
    · simp only [Int.natAbs_zero]
      omega

private theorem shift_monomial_le (p : Fin 2 → ℤ) (hp : ∀ i, (p i).natAbs ≤ 7)
    {z : ℤ} (hz : z.natAbs ≤ 2^420) {m : Exp2} (hm : m 0 + m 1 ≤ 5) (d : Exp2) :
    ((shiftAt p (monomial m z)).coeff d).natAbs ≤ 2^420 * 8^5 := by
  have hC : ∀ e, ((C z : Biv).coeff e).natAbs ≤ 2^420 := by
    intro e
    rw [coeff_C]
    split
    · exact hz
    · simp
  have h0 := shift_power_le _ 0 (hp 0) hC (m 0)
  have h1 := shift_power_le _ 1 (hp 1) h0 (m 1) d
  rw [Nat.mul_assoc, ← pow_add] at h1
  change ((aeval (fun i => X i + C (p i)) (monomial m z) : Biv).coeff d).natAbs ≤ _
  rw [monomial_fin_two, map_mul, map_pow, aeval_X, map_mul, map_pow, aeval_X, aeval_C]
  exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hm))

theorem shift_coeff_le {F : Biv} (hs : Small F) (p : Fin 2 → ℤ)
    (hp : ∀ i, (p i).natAbs ≤ 7) (d : Exp2) :
    ((shiftAt p F).coeff d).natAbs ≤ 2^440 := by
  have hc : F.support.card ≤ 21 := indices_five ▸ Finset.card_le_card (support_le hs.1)
  conv_lhs => rw [as_sum F, map_sum, MvPolynomial.coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ F.support, (2^420 * 8^5 : ℕ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      exact shift_monomial_le p hp (hs.2 m) (mem_indices.mp (support_le hs.1 hm)) d
    _ = F.support.card * (2^420 * 8^5) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 21 * (2^420 * 8^5) := Nat.mul_le_mul_right _ hc
    _ ≤ 2^440 := by decide +kernel

/-- If small quartics cannot vanish at the candidate then a nonzero small
quintic vanishing there has a degree-five prime factor. -/
theorem factor_large {n j : ℕ} {F : Biv} (hf : F ≠ 0) (hs : Small F)
    (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hl : ∀ A : Biv, A ≠ 0 → A.totalDegree ≤ 4 →
      (∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t →
        (eval ![(t:ℤ),(s:ℤ)] A).natAbs ≤ 2^2000) →
      eval ![(n:ℤ),(j:ℤ)] A ≠ 0) :
    ∃ A : Biv, Prime A ∧ A ∣ F ∧ A.totalDegree = 5 := by
  obtain ⟨A, ha, had, haz⟩ := prime_at_root _ hf hz
  refine ⟨A, ha, had, Nat.le_antisymm
    ((totalDegree_le_of_dvd_of_isDomain had hf).trans hs.1) ?_⟩
  by_contra! h
  refine hl A ha.ne_zero (by omega) ?_ haz
  intro t ht s hst
  have hp : ∀ i : Fin 2, (![(t:ℤ),(s:ℤ)] i).natAbs ≤ 7 := by
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp <;> omega
  exact (factor_eval_le hf had _ (shift_coeff_le hs _ hp)).trans
    (Nat.pow_le_pow_right (by decide) (by decide))

end Erdos699.Peaks.Eight.Quint
