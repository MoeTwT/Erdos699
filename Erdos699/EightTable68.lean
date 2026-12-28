module

public import Erdos699.EightTable69
public import Erdos699.EightFilteredCover

/-!
# Checking the table with 68 classes
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

def rowClasses68 := rowClasses69.filter fun a => decide (a ≠ 2256256)
def placements68 := positionsOf rowClasses68

theorem rowClasses68_check :
    rowClasses68.length = 68 ∧ rowClasses68.Nodup ∧ 2256256 ∉ rowClasses68 ∧
    (∀ a ∈ rowClasses68, a < 9261000) ∧ ⟨0,1,6,2⟩ ∉ placements68 := by
  decide +kernel

theorem placements68_length : placements68.length = 68 := by
  rw [placements68, positionsOf, List.length_map, rowClasses68_check.1]

theorem placements68_nodup : placements68.Nodup := by
  decide +kernel

theorem away_two68 :
    rowClasses68.filter missesTwo = [4043628, 4800628, 4886379, 5643379] := by
  decide +kernel

theorem away_two_even8_68 :
    rowClasses68.filter (fun r => missesTwo r && decide (r % 8 = 0)) = [] := by
  decide +kernel

theorem short0162_check :
    ∀ a ∈ rowClasses68, a % 25 ≠ 6 ∧ a % 45 ≠ 1 := by
  decide +kernel

theorem outside_short0162 {n : ℕ} (h : n % 25 = 6 ∨ n % 45 = 1) :
    n % 9261000 ∉ rowClasses68 := by
  intro hr
  have hne := short0162_check _ hr
  rw [Nat.mod_mod_of_dvd n (by decide : 25 ∣ 9261000),
      Nat.mod_mod_of_dvd n (by decide : 45 ∣ 9261000)] at hne
  exact h.elim hne.1 hne.2

theorem five_slot68_check : ∀ a ∈ rowClasses68, a % 125 < 6 := by
  decide +kernel

theorem outside_five_slot68 {n : ℕ} (h : 6 ≤ n % 125) : n % 9261000 ∉ rowClasses68 := by
  intro hr
  have ht := five_slot68_check _ hr
  rw [Nat.mod_mod_of_dvd n (by decide : 125 ∣ 9261000)] at ht
  exact (not_lt_of_ge h) ht

end Erdos699.CyclicEight
