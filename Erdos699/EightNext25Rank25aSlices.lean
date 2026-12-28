module

public import Erdos699.EightNext25Rank25aPacked
public import Erdos699.EightNext25RankSlice

import all Erdos699.EightNext25Rank25aPacked

/-!
# Use separate comparisons for consecutive rank intervals
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25aFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

theorem slice_amount (E : List Cell) (j : ℕ) :
    RankSlice.amount Cell.z E j = amount E j := by
  induction E generalizing j with
  | nil => rfl
  | cons e es ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

theorem slice_bound {i : ℕ} {E : List Cell} (he : table i E = true) (j : ℕ) :
    RankSlice.amount Cell.z E j ≤ scale := by
  rw [slice_amount]
  exact amount_le he j

theorem test_of_slices {P B : List Rated} {C : List Tail} {E : List Cell}
    {v M D H : ℕ} (he : table 0 E = true)
    (hp : ones (Seven.Analytic.raw P) = true) (hb : ones (Seven.Analytic.raw B) = true)
    (hr : Fast6.ready (Seven.Analytic.raw P) (Seven.Analytic.raw B) v M D = true)
    (hcost : ((Seven.Analytic.raw B).map Term.w).sum ≤ (C.map Tail.w).sum)
    (hmax : Sweep.last C ≤ H)
    (ha : RankSlice.Checked Cell.z (Seven.Analytic.raw P) (Seven.Analytic.raw B) C 0 E)
    (hi : Bands.Band (Seven.Analytic.raw P) (Seven.Analytic.raw B) C 0 E.length H)
    (r : ℕ) : Test P B C (mult r) (10000*r) (125*r) (2400000*r) scale := by
  intro q hq
  have hq' : 0 < q := by omega
  rcases lt_or_ge (2400000*r) (E.length*q) with h | h
  · have hh := ha _ ((Nat.div_lt_iff_lt_mul hq').mpr h)
    rw [Nat.zero_add, slice_amount] at hh
    rw [← integer_floors hp, ← integer_floors hb, ← integer_costs C hq'] at hh
    refine (Nat.mul_le_mul_left (125*r) hh).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (table_sound he hq') _
  apply le_trans _ (Nat.le_add_right _ _)
  apply Nat.mul_le_mul_left
  rcases lt_or_ge (2400000*r) (H*q) with h' | h'
  · simpa only [Nat.add_zero] using hi hq' h h'
  · exact finish hr hcost hq' ((Nat.mul_le_mul_right _ hmax).trans h')

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25aFloor
