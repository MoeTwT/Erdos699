module

public import Erdos699.EightEscapeColumns
public import Erdos699.EightContactBox

/-!
# Elimination relation for the auxiliary polynomial of degree at most seven

The two excess columns allow signed coefficients of height 2^200000.
The resulting coefficients of the univariate remainder are strictly
smaller than the lower bound on the candidate's first coordinate.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Escape
open Finset MvPolynomial

set_option Elab.async false
set_option maxHeartbeats 1200000

def remainder (a : Index → ℤ) : Biv := ∑ i ∈ range 37, C (last a i) * X 0 ^ i

theorem blocks (F G : Biv) (m : Exp2) (a : Index → ℤ) :
    ∑ i ∈ basis m, C (a i) * column F G i =
    multiplier (indices 31) (first a) * F + multiplier (allowed 29 m) (second a) * G +
    remainder a := by
  simp only [basis,sum_disjSum,column,multiplier,first,second,remainder,last,
    sum_mul,← mul_assoc,C_mul_monomial,mul_one]

theorem polynomial_relation {F G : Biv} (sf : Small F) (sg : G.totalDegree ≤ 7)
    (bg : ∀ d, (G.coeff d).natAbs ≤ 2^200000) {m : Exp2} (hm : m 0 + m 1 = 5) :
    ∃ a : Index → ℤ, (∃ i ∈ basis m, a i ≠ 0) ∧
    (∀ i ∈ range 37, (last a i).natAbs ≤ 2^71000000) ∧
    multiplier (indices 31) (first a) * F + multiplier (allowed 29 m) (second a) * G +
      remainder a = 0 := by
  obtain ⟨a,ha,hb,hc⟩ := bounded_dependence (basis m) (indices 36)
    (r := 71000000) (H := 200000) (b := 12)
    (by rw [basis_card hm]; decide) (by rw [basis_card hm, coordinates_card]; decide)
    (fun i e => (column F G i).coeff e) (fun i _ e _ => column_height sf bg i e)
  refine ⟨a,ha,fun i hi => hb (.inr i) (by simpa [basis] using hi),?_⟩
  rw [← blocks]
  ext e
  rw [coeff_sum]
  simp only [coeff_C_mul]
  by_cases he : e ∈ indices 36
  · exact hc e he
  apply sum_eq_zero
  intro i hi
  have hh : e ∉ (column F G i).support := fun h => he (support_le (column_degree sf sg i hi) h)
  rw [notMem_support_iff.mp hh,mul_zero]

end Erdos699.Peaks.Eight.Quint.Escape
