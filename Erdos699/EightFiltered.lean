module

public import Erdos699.EightPlacements
public import Erdos699.EightTwins
public import Erdos699.EightEarlySeven
public import Erdos699.EightEarlyBoth

/-!
# Removing three families of ordered placements for column eight
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option maxHeartbeats 9000000
set_option maxRecDepth 30000

def remaining : List Quad :=
  placements.filter fun w => decide (w ∉ Twins.excluded ∧ w ∉ LastSeven.excluded ∧
    w ∉ SevenAtTwo.excluded)

theorem remaining_length : remaining.length = 162 := by decide +kernel

theorem remaining_cover {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    Quad.pack pos ∈ remaining := by
  refine List.mem_filter.mpr ⟨placements_cover hij hj hbad ht hd, decide_eq_true ?_⟩
  exact ⟨Twins.impossible hij hj hbad ht hd, LastSeven.impossible hij hj hbad ht hd,
    SevenAtTwo.impossible hij hj hbad ht hd⟩

end Erdos699.Peaks.Eight
