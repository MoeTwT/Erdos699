module

public import Erdos699.EightFocusBox

/-! # Three independent directions per residue point

A direction has height at most 2^40 as in the fourteen-cell result.
Here we impose one more direction and use a different set of orders.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Trio
open Finset
set_option Elab.async false
set_option maxHeartbeats 2000000

def weight (t : ℕ) := [26,20,15,18,14,7,10,8].getD t 0

def axis (s : ℕ) := [9,6,4,2].getD s 0

def jet (t s : ℕ) := weight t - (axis s + axis (t-s))

def cost (t s : ℕ) := jet t s / 4

def allowed (V : Field) : Prop :=
  ∀ t s u : ℕ, t < 8 → s ≤ t → u < 3 → Focus.wide (V t s u)

theorem cost_le (t s : ℕ) : cost t s ≤ jet t s := Nat.div_le_self _ _

theorem sum_cost : (∑ t ∈ range 8, ∑ s ∈ range (t+1), cost t s) = 24 := by
  decide +kernel

theorem positive_cells : ∀ t ∈ range 8, ∀ s ∈ range (t+1),
    0 < cost t s ↔ t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 4 ∨
      (t = 6 ∧ 1 ≤ s ∧ s ≤ 5) ∨ (t = 7 ∧ 2 ≤ s ∧ s ≤ 5) := by
  decide +kernel

end Erdos699.Peaks.Eight.Quint.Pencil.Trio
