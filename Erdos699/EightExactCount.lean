module

public import Erdos699.EightExactGap
public import Erdos699.WindowFloor
public import Erdos699.EightTransferCount

/-!
# An absolute bound using the shorter span and the seven-term window

The cover, the growth rates and the old 354 centers are unchanged.
Each center uses the smallest sufficient chain length in a fixed list.
All row numbers, offsets and second indices remain unrestricted.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Exact
open Finset Nine ProfileSpeed ProfileSpeed.Refined
open Transfer (rate lengthBound length_spec)

set_option maxHeartbeats 24000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

def cost (t : Cell) := lengthBound (span (WindowCaps.floorAt t)) (rate t) (13*4000004)
  [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28]

theorem cost_spec (t : Cell) :
    span (WindowCaps.floorAt t) * (13*4000004)^(cost t) ≤ (rate t)^(cost t) := by
  apply length_spec
  exact (Nat.mul_le_mul_right _ (span_spec _).1).trans ((by decide :
    394*(13*4000004)^29 ≤ (16*4000004)^29).trans (Nat.pow_le_pow_left (le_max_left _ _) _))

theorem total_cost : (∑ t ∈ retained, cost t) = 4425 := by decide +kernel

theorem count_ge_seven {s : Finset ℕ}
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 4425 := by
  have hb (n : ℕ) (hn : n ∈ s) : ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
    obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    exact ⟨j,hij,hj,h⟩
  rw [← total_cost]
  refine Transfer.count_with (fun t => span (WindowCaps.floorAt t)) cost cost_spec ?_ ?_ hb
  · intro n m j k hij hj h hik hk h' he
    exact upper hij hj h hik hk h' he (WindowCaps.floor_spec hij hj h)
  intro n hn
  obtain ⟨j,hij,hj,h⟩ := hb n hn
  exact stays_retained hij hj h (tables_of_failure hij hj h)

end Erdos699.Peaks.Eight.Exact
