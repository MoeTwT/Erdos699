module

public import Erdos699.EightQuintColumns
public import Erdos699.EightQuintBoxLinear

/-!
# An integral relation with a univariate remainder

The dimension count applies to coefficient vectors. The degree bound
then makes this a polynomial identity at every point.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial

set_option Elab.async false
set_option maxHeartbeats 1200000

def multiplier (T : Finset Exp2) (a : Exp2 → ℤ) : Biv :=
  ∑ d ∈ T, monomial d (a d)

theorem coeff_multiplier (T : Finset Exp2) (a : Exp2 → ℤ) (d : Exp2) :
    (multiplier T a).coeff d = if d ∈ T then a d else 0 := by
  rw [multiplier,coeff_sum]
  simp [coeff_monomial]

theorem multiplier_support (T : Finset Exp2) (a : Exp2 → ℤ) :
    (multiplier T a).support ⊆ T := by
  intro d hd
  by_contra h
  apply mem_support_iff.mp hd
  rw [coeff_multiplier,ite_eq_right h]

def first (a : Index → ℤ) (e : Exp2) := a (.inl (.inl e))
def second (a : Index → ℤ) (e : Exp2) := a (.inl (.inr e))
def last (a : Index → ℤ) (i : ℕ) := a (.inr i)

def remainder (a : Index → ℤ) : Biv := ∑ i ∈ range 26, C (last a i) * X 0 ^ i

theorem blocks (F G : Biv) (m : Exp2) (a : Index → ℤ) :
    ∑ i ∈ basis m, C (a i) * column F G i =
    multiplier (indices 20) (first a) * F + multiplier (allowed m) (second a) * G +
    remainder a := by
  simp only [basis,sum_disjSum,column,multiplier,first,second,remainder,last,
    sum_mul,← mul_assoc,C_mul_monomial,mul_one]

theorem polynomial_relation {F G : Biv} (sf : Small F) (sg : Small G)
    {m : Exp2} (hm : m 0 + m 1 = 5) :
    ∃ a : Index → ℤ, (∃ i ∈ basis m, a i ≠ 0) ∧
    (∀ i ∈ range 26, (last a i).natAbs ≤ 2^160000) ∧
    multiplier (indices 20) (first a) * F + multiplier (allowed m) (second a) * G +
      remainder a = 0 := by
  obtain ⟨a,ha,hb,hc⟩ := dependence (basis m) (indices 25) (basis_card hm) coordinates_card
    (fun i e => (column F G i).coeff e) (fun i _ e _ => column_small sf sg i e)
  refine ⟨a,ha,fun i hi => hb (.inr i) (by simpa [basis] using hi),?_⟩
  rw [← blocks]
  ext e
  rw [coeff_sum]
  simp only [coeff_C_mul]
  by_cases he : e ∈ indices 25
  · exact hc e he
  apply sum_eq_zero
  intro i hi
  have hh : e ∉ (column F G i).support := fun h => he (support_le (column_degree sf sg i hi) h)
  rw [notMem_support_iff.mp hh,mul_zero]

end Erdos699.Peaks.Eight.Quint
