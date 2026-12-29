module

public import Erdos699.EightDoubleBox
import Erdos699.EightFiveMoments
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Integral factor heights for degree ten

At each point of the eleven by eleven grid, a factor value divides at
least one nonzero translated coefficient of the original polynomial.
An integer inverse Vandermonde matrix, scaled by 10!, recovers the
coefficients of the factor from these values, with no division in ℤ.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 5000

theorem decic_shift_height {F : Biv} (df : F.totalDegree ≤ 10)
    (bf : ∀ d, (F.coeff d).natAbs ≤ 2^3000) (p : Fin 2 → ℤ)
    (hp : ∀ i, (p i).natAbs ≤ 10) (d : Exp2) :
    ((shiftAt p F).coeff d).natAbs ≤ 2^3050 := by
  have hc : F.support.card ≤ 66 := (card_le_card (support_le df)).trans
    (by rw [indices_card]; decide +kernel)
  conv_lhs => rw [as_sum F, map_sum, MvPolynomial.coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hC (z : ℤ) : shiftAt p (C z) = C z := aeval_C _ _
  calc
    _ ≤ ∑ _m ∈ F.support, (2^3000 * 11^10 : ℕ) := by
      apply sum_le_sum
      intro m hm
      have he : (monomial m (F.coeff m) : Biv) = C (F.coeff m) * monomial m 1 := by
        rw [C_mul_monomial, mul_one]
      rw [he, map_mul, hC, coeff_C_mul, Int.natAbs_mul]
      exact Nat.mul_le_mul (bf m) ((translate_monomial_le hp m d).trans
        (Nat.pow_le_pow_right (by decide) (mem_indices.mp (support_le df hm))))
    _ = F.support.card * (2^3000 * 11^10) := by rw [sum_const, smul_eq_mul]
    _ ≤ 66 * (2^3000 * 11^10) := Nat.mul_le_mul_right _ hc
    _ ≤ 2^3050 := by decide +kernel

namespace Decic

/-- Row i is the coefficient of X^i in the eleven Lagrange polynomials
on 0 through 10, multiplied by 10! -/
private def weights : ℕ → List ℤ
  | 0 => [3628800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => [-10628640, 36288000, -81648000, 145152000, -190512000, 182891520, -127008000, 62208000, -20412000, 4032000, -362880]
  | 2 => [12753576, -69998400, 198320400, -376761600, 510375600, -499105152, 350834400, -173318400, 57234600, -11361600, 1026576]
  | 3 => [-8409500, 57537360, -187795260, 384555840, -541968840, 542959200, -387902760, 193872960, -64584540, 12908240, -1172700]
  | 4 => [3416930, -26557640, 95316120, -208194720, 306006540, -315246960, 229682040, -116466720, 39230370, -7909640, 723680]
  | 5 => [-902055, 7611660, -29222865, 67278960, -102887190, 109163880, -81312210, 41937840, -14316435, 2917740, -269325]
  | 6 => [157773, -1408890, 5684805, -13655880, 21636090, -23630796, 18019890, -9472680, 3284505, -678090, 63273]
  | 7 => [-18150, 168840, -707490, 1758960, -2874060, 3225600, -2518740, 1351440, -476910, 99960, -9450]
  | 8 => [1320, -12660, 54630, -139680, 234360, -269640, 215460, -118080, 42480, -9060, 870]
  | 9 => [-55, 540, -2385, 6240, -10710, 12600, -10290, 5760, -2115, 460, -45]
  | 10 => [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1]
  | _ => []

private def w (i k : ℕ) : ℤ := (weights i).getD k 0

private theorem moments :
    ∀ i ∈ range 11, ∀ j ∈ range 11, (∑ k ∈ range 11, w i k * (k:ℤ)^j) =
      if j = i then 3628800 else 0 := by decide +kernel

private theorem weight_bound :
    ∀ i ∈ range 11, ∀ k ∈ range 11, (w i k).natAbs ≤ 2^32 := by decide +kernel


private def pt (k : ℕ × ℕ) := ![(k.1 : ℤ), (k.2 : ℤ)]

private def coeffWeight (e : Exp2) (k : ℕ × ℕ) : ℤ := w (e 0) k.1 * w (e 1) k.2

private theorem project {e d : Exp2} (he : e 0 + e 1 ≤ 10) (hd : d 0 + d 1 ≤ 10)
    (a : ℤ) :
    (∑ k ∈ range 11 ×ˢ range 11, coeffWeight e k *
      (a * (k.1:ℤ)^(d 0) * (k.2:ℤ)^(d 1))) =
      if d = e then a * (3628800 * 3628800) else 0 := by
  have hx := moments (e 0) (mem_range.mpr (by omega)) (d 0) (mem_range.mpr (by omega))
  have hy := moments (e 1) (mem_range.mpr (by omega)) (d 1) (mem_range.mpr (by omega))
  calc
    _ = a * (∑ x ∈ range 11, w (e 0) x * (x:ℤ)^(d 0)) *
        (∑ y ∈ range 11, w (e 1) y * (y:ℤ)^(d 1)) := by
      rw [sum_product]
      conv_rhs => lhs; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro y _
      simp only [coeffWeight]
      ring
    _ = _ := by
      rw [hx, hy]
      by_cases h : d = e
      · subst d; simp [mul_assoc]
      by_cases h0 : d 0 = e 0
      · have h1 : d 1 ≠ e 1 := by
          intro h1
          apply h
          ext i
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · exact h0
          · exact h1
        simp [h1, h]
      simp [h0, h]

private theorem recover {A : Biv} (da : A.totalDegree ≤ 10)
    {e : Exp2} (he : e ∈ A.support) :
    (∑ k ∈ range 11 ×ˢ range 11, coeffWeight e k * eval (pt k) A) =
      A.coeff e * (3628800 * 3628800) := by
  simp only [pt, eval_xy_sum, Finset.mul_sum]
  rw [sum_comm, sum_eq_single_of_mem e he]
  · rw [project (mem_indices.mp (support_le da he)) (mem_indices.mp (support_le da he)),
      ite_eq_left rfl]
  · intro d hd hne
    rw [project (mem_indices.mp (support_le da he)) (mem_indices.mp (support_le da hd)),
      ite_eq_right hne]

theorem grid_height {A : Biv} (da : A.totalDegree ≤ 10)
    (h : ∀ p : Fin 2 → ℤ, (∀ i, (p i).natAbs ≤ 10) → (eval p A).natAbs ≤ 2^3050) :
    ∀ e, (A.coeff e).natAbs ≤ 2^4000 := by
  intro e
  by_cases he : e ∈ A.support
  · have he' := mem_indices.mp (support_le da he)
    have hb (k) (hk : k ∈ range 11 ×ˢ range 11) :
        (coeffWeight e k * eval (pt k) A).natAbs ≤ 2^32 * 2^32 * 2^3050 := by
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
      0 < ((3628800:ℤ) * 3628800).natAbs)).trans (hb'.trans ?_)
    decide +kernel
  rw [notMem_support_iff.mp he]
  exact Nat.zero_le _

end Decic

/-- All integral factors of a nonzero bounded decic have bounded coefficients. -/
theorem decic_factor_height {F A : Biv} (hf : F ≠ 0) (df : F.totalDegree ≤ 10)
    (bf : ∀ d, (F.coeff d).natAbs ≤ 2^3000) (had : A ∣ F) :
    ∀ d, (A.coeff d).natAbs ≤ 2^4000 := by
  apply Decic.grid_height ((totalDegree_le_of_dvd_of_isDomain had hf).trans df)
  intro p hp
  exact factor_eval_le hf had p (decic_shift_height df bf p hp)

end Erdos699.Peaks.Eight.Quint
