module

public import Erdos699.EightTable70
public import Erdos699.EightFilteredCover

/-!
# Checking the table with 69 classes
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

def rowClasses69 := rowClasses70.filter fun a => decide (a ≠ 5217376)
def placements69 := positionsOf rowClasses69

theorem rowClasses69_check :
    rowClasses69.length = 69 ∧ rowClasses69.Nodup ∧ 5217376 ∉ rowClasses69 ∧
    (∀ a ∈ rowClasses69, a < 9261000) ∧ ⟨0,4,1,3⟩ ∉ placements69 := by
  decide +kernel

theorem placements69_length : placements69.length = 69 := by
  rw [placements69, positionsOf, List.length_map, rowClasses69_check.1]

theorem placements69_nodup : placements69.Nodup := by
  decide +kernel

theorem away_two69 :
    rowClasses69.filter missesTwo = [4043628, 4800628, 4886379, 5643379] := by
  decide +kernel

theorem away_two_even8_69 :
    rowClasses69.filter (fun r => missesTwo r && decide (r % 8 = 0)) = [] := by
  decide +kernel

theorem short31_check :
    ∀ a ∈ rowClasses69, a % 63 ≠ 31 ∧ a % 105 ≠ 31 := by
  decide +kernel

theorem outside_short31 {n : ℕ} (h : n % 63 = 31 ∨ n % 105 = 31) :
    n % 9261000 ∉ rowClasses69 := by
  intro hr
  have hne := short31_check _ hr
  rw [Nat.mod_mod_of_dvd n (by decide : 63 ∣ 9261000),
      Nat.mod_mod_of_dvd n (by decide : 105 ∣ 9261000)] at hne
  exact h.elim hne.1 hne.2

end Erdos699.CyclicEight
