module

public import Erdos699.EightFactorFifteen
import all Erdos699.EightFactorFifteen
import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# A sharper coefficient estimate for small factors

Translating to the sixteen by sixteen grid costs at most 70 bits.
Interpolating an integral factor from its values costs at most 120 more.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 5000

theorem shift_height_bits {r : ℕ} {F : Biv} (df : F.totalDegree ≤ 15)
    (bf : ∀ d, (F.coeff d).natAbs ≤ 2^r) (p : Fin 2 → ℤ)
    (hp : ∀ i, (p i).natAbs ≤ 15) (d : Exp2) :
    ((shiftAt p F).coeff d).natAbs ≤ 2^(r+70) := by
  have hc : F.support.card ≤ 136 := (card_le_card (support_le df)).trans
    (by rw [indices_card]; decide +kernel)
  conv_lhs => rw [as_sum F, map_sum, MvPolynomial.coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hC (z : ℤ) : shiftAt p (C z) = C z := aeval_C _ _
  calc
    _ ≤ ∑ _m ∈ F.support, (2^r * 16^15 : ℕ) := by
      apply sum_le_sum
      intro m hm
      have he : (monomial m (F.coeff m) : Biv) = C (F.coeff m) * monomial m 1 := by
        rw [C_mul_monomial, mul_one]
      rw [he, map_mul, hC, coeff_C_mul, Int.natAbs_mul]
      exact Nat.mul_le_mul (bf m) ((translate_monomial_le hp m d).trans
        (Nat.pow_le_pow_right (by decide) (mem_indices.mp (support_le df hm))))
    _ = F.support.card * (2^r * 16^15) := by rw [sum_const, smul_eq_mul]
    _ ≤ 136 * (2^r * 16^15) := Nat.mul_le_mul_right _ hc
    _ ≤ 2^(r+70) := by
      rw [Nat.mul_left_comm,pow_add]
      exact Nat.mul_le_mul_left _ (by decide)

namespace Fifteen

theorem grid_height_bits {r : ℕ} {A : Biv} (da : A.totalDegree ≤ 15)
    (h : ∀ p : Fin 2 → ℤ, (∀ i, (p i).natAbs ≤ 15) → (eval p A).natAbs ≤ 2^r) :
    ∀ e, (A.coeff e).natAbs ≤ 2^(r+120) := by
  intro e
  by_cases he : e ∈ A.support
  · have he' := mem_indices.mp (support_le da he)
    have hb (k) (hk : k ∈ range 16 ×ˢ range 16) :
        (coeffWeight e k * eval (pt k) A).natAbs ≤ 2^56 * 2^56 * 2^r := by
      obtain ⟨hx, hy⟩ := mem_product.mp hk
      rw [coeffWeight, Int.natAbs_mul, Int.natAbs_mul]
      refine Nat.mul_le_mul (Nat.mul_le_mul (weight_bound (e 0) (mem_range.mpr (by omega)) _ hx)
        (weight_bound (e 1) (mem_range.mpr (by omega)) _ hy)) (h _ ?_)
      intro i
      rw [mem_range] at hx hy
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [pt] <;> omega
    have hb' := (Int.natAbs_sum_le _ _).trans (sum_le_sum hb)
    rw [recover da he, Int.natAbs_mul, sum_const, smul_eq_mul, card_product,
      card_range] at hb'
    refine (Nat.le_mul_of_pos_right _ (by decide :
      0 < ((1307674368000:ℤ) * 1307674368000).natAbs)).trans (hb'.trans ?_)
    rw [pow_add, Nat.mul_comm (2^r), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide : 16*16*(2^56*2^56) ≤ 2^120)
  rw [notMem_support_iff.mp he]
  exact Nat.zero_le _

end Fifteen


theorem factor_height_bits {F A : Biv} {r : ℕ} (hf : F ≠ 0) (df : F.totalDegree ≤ 15)
    (bf : ∀ d, (F.coeff d).natAbs ≤ 2^r) (had : A ∣ F) :
    ∀ d, (A.coeff d).natAbs ≤ 2^(r+190) := by
  rw [show r+190 = r+70+120 by omega]
  apply Fifteen.grid_height_bits ((totalDegree_le_of_dvd_of_isDomain had hf).trans df)
  intro p hp
  exact factor_eval_le hf had p (shift_height_bits df bf p hp)

end Erdos699.Peaks.Eight.Quint
