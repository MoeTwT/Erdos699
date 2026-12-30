module

public import Erdos699.EightFocusSlopes

/-! # A large reduced denominator forces a large second block -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Outer
open Slots
set_option Elab.async false

theorem sparse_row {n j t s p : ℕ} (hp : p ∈ cellSet n j t s)
    (hd : 2^40 < (Focus.slope n j p).1) :
    2^40 < (n % (top n 8 p)^2) / top n 8 p ∧
    (n % (top n 8 p)^2) / top n 8 p < top n 8 p ∧
    2^40 * top n 8 p < n := by
  have hq : 0 < top n 8 p := pow_pos (cell_prime hp).1.pos _
  have ha : 2^40 < Focus.high n p (depth n 8 p) := by
    unfold Focus.slope Focus.reducePair at hd
    exact hd.trans_le (Nat.div_le_self _ _)
  have hh : 2^40 < (n % (top n 8 p)^2) / top n 8 p := by
    simpa only [top, sq, Focus.high, pow_add] using ha
  refine ⟨hh, (Nat.div_lt_iff_lt_mul hq).mpr ?_, ?_⟩
  · rw [← sq]
    exact Nat.mod_lt _ (pow_pos hq 2)
  exact (Nat.mul_lt_mul_of_pos_right hh hq).trans_le
    ((Nat.div_mul_le_self _ _).trans (Nat.mod_le _ _))

end Erdos699.Peaks.Eight.Quint.Pencil.Outer
