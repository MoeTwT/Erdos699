module

public import Erdos699.EightTable71
public import Erdos699.EightFilteredCover

/-!
# Checking the table with 70 classes
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

def rowClasses70 := rowClasses71.filter fun a => decide (a ≠ 928504)
def placements70 := positionsOf rowClasses70

theorem rowClasses70_check :
    rowClasses70.length = 70 ∧ rowClasses70.Nodup ∧ 928504 ∉ rowClasses70 ∧
    (∀ a ∈ rowClasses70, a < 9261000) ∧ ⟨0,1,4,3⟩ ∉ placements70 := by
  decide +kernel

theorem placements70_length : placements70.length = 70 := by
  rw [placements70, positionsOf, List.length_map, rowClasses70_check.1]

theorem placements70_nodup : placements70.Nodup := by
  decide +kernel

theorem away_two70 :
    rowClasses70.filter missesTwo = [4043628, 4800628, 4886379, 5217376, 5643379] := by
  decide +kernel

theorem away_two_even8_70 :
    rowClasses70.filter (fun r => missesTwo r && decide (r % 8 = 0)) = [5217376] := by
  decide +kernel

end Erdos699.CyclicEight
