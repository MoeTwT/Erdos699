module

public import Erdos699.EightRaisedHeight
public import Erdos699.EightRaisedCap25
public import Erdos699.EightHighUpper
import all Erdos699.EightRaisedHeight
import Erdos699.EightFiveMoments
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Coefficients of a factor of a polynomial of total degree at most 29

Reuse the inverse Vandermonde identities on the 36 by 36 grid.
The degree of the dividend limits the size of every translated
coefficient. The factorials in the recovery identity then save
enough bits to keep the height below the required threshold.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open MvPolynomial Finset ShortSpan

set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1000000

theorem shift_height29 {F : Biv} (df : F.totalDegree ≤ 29)
    (bf : ∀ d, (F.coeff d).natAbs ≤ 2^3740) (p : Fin 2 → ℤ)
    (hp : ∀ i, (p i).natAbs ≤ 35) (d : Exp2) :
    ((shiftAt p F).coeff d).natAbs ≤ 2^3900 := by
  have hc : F.support.card ≤ 465 := (card_le_card (support_le df)).trans
    (by rw [indices_card]; decide +kernel)
  conv_lhs => rw [as_sum F, map_sum, MvPolynomial.coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hC (z : ℤ) : shiftAt p (C z) = C z := aeval_C _ _
  calc
    _ ≤ ∑ _m ∈ F.support, (2^3740 * 36^29 : ℕ) := by
      apply sum_le_sum
      intro m hm
      have he : (monomial m (F.coeff m) : Biv) = C (F.coeff m) * monomial m 1 := by
        rw [C_mul_monomial, mul_one]
      rw [he, map_mul, hC, coeff_C_mul, Int.natAbs_mul]
      exact Nat.mul_le_mul (bf m) ((translate_monomial_le hp m d).trans
        (Nat.pow_le_pow_right (by decide) (mem_indices.mp (support_le df hm))))
    _ = F.support.card * (2^3740 * 36^29) := by rw [sum_const, smul_eq_mul]
    _ ≤ 465 * (2^3740 * 36^29) := Nat.mul_le_mul_right _ hc
    _ ≤ 2^3900 := by decide +kernel

open Raised.Grid in
private theorem grid_height27 {A : Biv} (da : A.totalDegree ≤ 35)
    (h : ∀ p : Fin 2 → ℤ, (∀ i, (p i).natAbs ≤ 35) → (eval p A).natAbs ≤ 2^3900) :
    ∀ e, (A.coeff e).natAbs ≤ 2^4000 := by
  intro e
  by_cases he : e ∈ A.support
  · have he' := mem_indices.mp (support_le da he)
    have hb (k) (hk : k ∈ range 36 ×ˢ range 36) :
        (coeffWeight e k * eval (pt k) A).natAbs ≤ 2^170 * 2^170 * 2^3900 := by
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
    apply Nat.le_of_mul_le_mul_right _ (by decide :
      0 < ((10333147966386144929666651337523200000000:ℤ) * 10333147966386144929666651337523200000000).natAbs)
    refine hb'.trans ?_
    decide +kernel
  rw [notMem_support_iff.mp he]
  exact Nat.zero_le _

theorem factor27_height {F A : Biv} (hf : F ≠ 0) (df : F.totalDegree ≤ 29)
    (bf : ∀ d, (F.coeff d).natAbs ≤ 2^3740) (had : A ∣ F) (ha : A.totalDegree ≤ 27) :
    ∀ d, (A.coeff d).natAbs ≤ 2^4000 := by
  apply grid_height27 (ha.trans (by decide))
  intro p hp
  exact factor_eval_le hf had p (shift_height29 df bf p hp)

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem factor27_low {F : Biv} (hf : Prime F) (_ha : F.totalDegree ≤ 27)
    (ht : ∀ d, (F.coeff d).natAbs ≤ 2^4000) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0) :
    10 ≤ F.totalDegree := by
  by_contra! h
  obtain ⟨μ,c⟩ := bounded_prime hij hj hbad hr hf (by omega) ht hz
  have := fourteen hij hj hbad hr c
  omega

theorem factor27 {G F : Biv} (hg : G ≠ 0) (hd : G.totalDegree ≤ 29)
    (ht : ∀ e, (G.coeff e).natAbs ≤ 2^3740) (hf : Prime F)
    (ha : F.totalDegree ≤ 27) (hdiv : F ∣ G) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0) :
    10 ≤ F.totalDegree ∧ (∀ e, (F.coeff e).natAbs ≤ 2^4000) := by
  have hb := factor27_height hg hd ht hdiv ha
  exact ⟨factor27_low hij hj hbad hr hf ha hb hz,hb⟩

end Erdos699.Peaks.Eight.Quint.Geo.High
