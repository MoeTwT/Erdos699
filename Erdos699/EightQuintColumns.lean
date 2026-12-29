module

public import Erdos699.EightQuintIndices
public import Mathlib.Data.Finset.Sum

/-!
# Three blocks of polynomials for elimination

For a leading exponent m of degree five, exclude multiples of m
from the second block. The two blocks have 231 and 95 columns.
Adding the 26 powers of X gives 352 columns in 351 coordinates.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial

set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

abbrev Index := (Exp2 ⊕ Exp2) ⊕ ℕ

def allowed (m : Exp2) := indices 20 \ ((indices 15).image fun e => m + e)

def basis (m : Exp2) : Finset Index := ((indices 20).disjSum (allowed m)).disjSum (range 26)

theorem excludes {m d : Exp2} (hm : m 0 + m 1 = 5) (hd : d ∈ allowed m) : ¬ m ≤ d := by
  obtain ⟨hd',hn⟩ := mem_sdiff.mp hd
  have h := mem_indices.mp hd'
  intro he
  apply hn
  refine mem_image.mpr ⟨d-m, mem_indices.mpr ?_,add_tsub_cancel_of_le he⟩
  have hx := he 0
  have hy := he 1
  simp only [Finsupp.tsub_apply]
  omega

private theorem inside {m : Exp2} (hm : m 0 + m 1 = 5) :
    ((indices 15).image fun e => m + e) ⊆ indices 20 := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := mem_image.mp hd
  rw [mem_indices] at he ⊢
  simp only [add_apply]
  omega

theorem basis_card {m : Exp2} (hm : m 0 + m 1 = 5) : (basis m).card = 352 := by
  rw [basis,card_disjSum,card_disjSum,card_range,allowed,card_sdiff_of_subset (inside hm),
    card_image_of_injective _ (add_right_injective m),indices_card,indices_card]
  decide +kernel

theorem coordinates_card : (indices 25).card = 351 := by rw [indices_card]; decide +kernel

def column (F G : Biv) : Index → Biv
  | .inl (.inl e) => monomial e 1 * F
  | .inl (.inr e) => monomial e 1 * G
  | .inr i => X 0 ^ i

theorem column_small {F G : Biv} (sf : Small F) (sg : Small G)
    (i : Index) (d : Exp2) : ((column F G i).coeff d).natAbs ≤ 2^420 := by
  have bound {P : Biv} (h : Small P) (e : Exp2) :
      ((monomial e 1 * P).coeff d).natAbs ≤ 2^420 := by
    rw [coeff_monomial_mul']
    split
    · rw [one_mul]; exact h.2 _
    simp
  rcases i with (e|e)|i
  · exact bound sf e
  · exact bound sg e
  rw [column,X_pow_eq_monomial,coeff_monomial]
  split <;> simp

theorem column_degree {F G : Biv} (sf : Small F) (sg : Small G)
    {m : Exp2} (i : Index) (hi : i ∈ basis m) : (column F G i).totalDegree ≤ 25 := by
  have bound {P : Biv} (h : Small P) {d : Exp2} (hd : d ∈ indices 20) :
      (monomial d 1 * P).totalDegree ≤ 25 := by
    refine (totalDegree_mul ..).trans (Nat.add_le_add ?_ h.1)
    rw [totalDegree_monomial _ one_ne_zero,exp_sum]
    exact mem_indices.mp hd
  rcases i with (e|e)|i
  · apply bound sf
    simpa [basis] using hi
  · apply bound sg
    exact (mem_sdiff.mp (show e ∈ allowed m from by simpa [basis] using hi)).1
  · rw [column,totalDegree_X_pow]
    simpa [basis,Nat.lt_succ_iff] using hi

end Erdos699.Peaks.Eight.Quint
