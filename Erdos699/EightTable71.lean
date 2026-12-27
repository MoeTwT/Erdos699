module

public import Erdos699.EightTable72
public import Erdos699.EightFilteredCover

/-!
# Checking the table with 71 classes
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

def rowClasses71 := rowClasses72.filter fun a => decide (a ≠ 2442504)
def placements71 := positionsOf rowClasses71

theorem rowClasses71_check :
    rowClasses71.length = 71 ∧ rowClasses71.Nodup ∧ 2442504 ∉ rowClasses71 ∧
    (∀ a ∈ rowClasses71, a < 9261000) ∧ ⟨0,3,4,1⟩ ∉ placements71 := by
  decide +kernel

theorem placements71_length : placements71.length = 71 := by
  rw [placements71, positionsOf, List.length_map, rowClasses71_check.1]

theorem placements71_nodup : placements71.Nodup := by
  decide +kernel

theorem away_two71 :
    rowClasses71.filter missesTwo = [928504, 4043628, 4800628, 4886379, 5217376, 5643379] := by
  decide +kernel

theorem away_two_even8_71 :
    rowClasses71.filter (fun r => missesTwo r && decide (r % 8 = 0)) = [928504, 5217376] := by
  decide +kernel

end Erdos699.CyclicEight
