module

public import Erdos699.EightTangentBoxHeight
public import Erdos699.EightTangentBoxLinear

/-! # Simultaneous integral solution for both directions on the grid -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open Finset MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 4000

theorem solution (V : Field)
    (hv : ∀ t s u : ℕ, t < 8 → s ≤ t → u < 2 → small (V t s u)) :
    ∃ a : Exp2 → ℤ, (∃ d ∈ indices 27, a d ≠ 0) ∧
      (∀ d ∈ indices 27, (a d).natAbs ≤ 2^3848) ∧
      (∀ R ∈ rows, ∑ d ∈ indices 27, a d * functional V R (monomial d 1) = 0) :=
  row_dependence (indices 27) rows (r:=3848) (b:=9) rowBits
    (by rw [indices_card]; decide +kernel) bits_fit (M V) (cell_bound hv)

end Erdos699.Peaks.Eight.Quint.Pencil
