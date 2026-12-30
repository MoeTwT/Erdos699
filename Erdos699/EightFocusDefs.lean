module

public import Erdos699.EightTangentStrong

/-! # A two-direction test supported on fourteen cells

Two products over the column offsets contribute the same weights on
both sides. The remaining order is imposed by a degree-27 polynomial.
Outside the indicated cells every layer below that order vanishes.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Focus
open Finset
set_option Elab.async false
set_option maxHeartbeats 2000000

def weight (t : ℕ) := [19,15,11,13,11,5,7,6].getD t 0

def axis (s : ℕ) := [6,4,2].getD s 0

def jet (t s : ℕ) := weight t - (axis s + axis (t-s))

def inside (t s : ℕ) : Bool := decide (s < 4 ∧ t-s < 4 ∧ s ≤ t-s+2 ∧ t-s ≤ s+2)

def cost (t s : ℕ) := if inside t s then jet t s / 3 else 0

theorem cost_le (t s : ℕ) : cost t s ≤ jet t s := by
  unfold cost
  split <;> omega

theorem sum_cost : (∑ t ∈ range 8, ∑ s ∈ range (t+1), cost t s) = 21 := by
  decide +kernel

theorem inside_iff : ∀ t ∈ range 8, ∀ s ∈ range (t+1),
    0 < cost t s ↔ s < 4 ∧ t-s < 4 ∧ s ≤ t-s+2 ∧ t-s ≤ s+2 := by
  decide +kernel

end Erdos699.Peaks.Eight.Quint.Pencil.Focus
