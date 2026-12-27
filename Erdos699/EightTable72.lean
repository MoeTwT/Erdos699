module

public import Erdos699.EightOrders73
public import Erdos699.EightFilteredCover

/-!
# Checking the table with 72 classes
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

def rowClasses72 := rowClasses73.filter fun a => decide (a ≠ 3872128)
def placements72 := positionsOf rowClasses72

theorem rowClasses72_check :
    rowClasses72.length = 72 ∧ rowClasses72.Nodup ∧ 3872128 ∉ rowClasses72 ∧
    (∀ a ∈ rowClasses72, a < 9261000) ∧ ⟨0,4,3,1⟩ ∉ placements72 := by
  decide +kernel

theorem placements72_length : placements72.length = 72 := by
  rw [placements72, positionsOf, List.length_map, rowClasses72_check.1]

theorem placements72_nodup : placements72.Nodup := by
  decide +kernel

theorem away_two72 :
    rowClasses72.filter missesTwo = [928504, 2442504, 4043628, 4800628, 4886379, 5217376, 5643379] := by
  decide +kernel

theorem away_two_even8_72 :
    rowClasses72.filter (fun r => missesTwo r && decide (r % 8 = 0)) = [928504, 2442504, 5217376] := by
  decide +kernel

end Erdos699.CyclicEight
