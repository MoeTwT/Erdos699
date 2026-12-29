module

public import Erdos699.EightQuintIndices
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finset.Max

/-! # A low-degree term of a product

Break ties between terms of the same degree by lexicographic order. The
sum of the two least exponents then has just one nonzero summand in its
convolution, so the low-order terms of a product cannot all cancel.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option maxHeartbeats 700000

private theorem first_term {P : Biv} {k : ℕ}
    (hp : ∃ d ∈ P.support, d 0 + d 1 ≤ k) :
    ∃ d ∈ P.support, d 0 + d 1 ≤ k ∧ ∀ e ∈ P.support, toDegLex d ≤ toDegLex e := by
  obtain ⟨e, he, hk⟩ := hp
  obtain ⟨d, hd, hm⟩ := exists_min_image P.support toDegLex ⟨e, he⟩
  have h : d.degree ≤ e.degree := Finsupp.DegLex.monotone_degree (hm e he)
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two] at h
  exact ⟨d, hd, h.trans hk, hm⟩

/-- Upper bounds on the orders of two polynomials give an upper bound
on the order of their product over the integers. -/
theorem order_mul_le {P Q : Biv} {k l : ℕ}
    (hp : ∃ d ∈ P.support, d 0 + d 1 ≤ k) (hq : ∃ d ∈ Q.support, d 0 + d 1 ≤ l) :
    ∃ d ∈ (P * Q).support, d 0 + d 1 ≤ k + l := by
  obtain ⟨a, ha, hk, hmin⟩ := first_term hp
  obtain ⟨b, hb, hl, hmin'⟩ := first_term hq
  refine ⟨a+b, mem_support_iff.mpr ?_, by simp only [add_apply]; omega⟩
  rw [MvPolynomial.coeff_mul, sum_eq_single_of_mem (a,b) (mem_antidiagonal.mpr rfl)]
  · exact mul_ne_zero (mem_support_iff.mp ha) (mem_support_iff.mp hb)
  rintro ⟨i,j⟩ hij hne
  change P.coeff i * Q.coeff j = 0
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ Q.support
    · have he : i + j = a + b := mem_antidiagonal.mp hij
      have hia : i ≠ a := by
        rintro rfl
        exact hne (Prod.ext rfl (add_left_cancel he))
      have hlt := add_lt_add_of_lt_of_le
        (lt_of_le_of_ne (hmin i hi) (fun h => hia (toDegLex_injective h.symm))) (hmin' j hj)
      rw [← toDegLex_add, ← toDegLex_add, he] at hlt
      exact (lt_irrefl _ hlt).elim
    · rw [notMem_support_iff.mp hj, mul_zero]
  · rw [notMem_support_iff.mp hi, zero_mul]

end Erdos699.Peaks.Eight.Quint
