module

public import Erdos699.EightOrder2061

/-!
# The residue table after removing 6210 and 7021

In particular no surviving quadruple has a coordinate equal to seven.
The table is checked independently of the two exclusion proofs.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

def rowClasses74 : List ℕ :=
  rowClasses76.filter fun a => decide (a ≠ 6545126 ∧ a ≠ 5516127)

def placements74 : List Quad := rowClasses74.map fun a => residues a 3

theorem rowClasses74_check :
    rowClasses74.length = 74 ∧ rowClasses74.Nodup ∧
    6545126 ∉ rowClasses74 ∧ 5516127 ∉ rowClasses74 ∧
    (∀ a ∈ rowClasses74, a < 9261000) ∧
    ⟨6,2,1,0⟩ ∉ placements74 ∧ ⟨7,0,2,1⟩ ∉ placements74 := by
  decide +kernel

theorem placements74_length : placements74.length = 74 := by
  rw [placements74, List.length_map, rowClasses74_check.1]

theorem placements74_small : ∀ q ∈ placements74, q.LE ⟨6,6,6,6⟩ := by
  decide +kernel

theorem residue74_small : ∀ a ∈ rowClasses74,
    a % 8 ≠ 7 ∧ a % 9 ≠ 7 ∧ a % 25 ≠ 7 ∧ a % 49 ≠ 7 := by
  decide +kernel

end Erdos699.CyclicEight
