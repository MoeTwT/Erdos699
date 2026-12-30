module

public import Erdos699.EightFocusBox
public import Erdos699.EightFocusOrder

/-! # A second test disjoint from the fourteen active cells

At every active cell we impose only ordinary orders, so all directional
losses are forced into a different part of the grid.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Outer
open Finset
set_option Elab.async false
set_option maxHeartbeats 2100000

def weight (t : ℕ) := [29,24,19,22,17,10,12,11].getD t 0

def axis (s : ℕ) := [11,9,6,3].getD s 0

def jet (t s : ℕ) := weight t - (axis s + axis (t-s))

def cost (t s : ℕ) := if Focus.inside t s then 0 else jet t s / 3

theorem cost_le (t s : ℕ) : cost t s ≤ jet t s := by
  unfold cost
  split <;> omega

theorem sum_cost : (∑ t ∈ range 8, ∑ s ∈ range (t+1), cost t s) = 20 := by
  decide +kernel

def region (t s : ℕ) : Prop :=
  (t = 3 ∧ (s = 0 ∨ s = 3)) ∨ (t = 4 ∧ (s = 0 ∨ s = 4)) ∨
    (t = 6 ∧ (s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 5)) ∨ (t = 7 ∧ 2 ≤ s ∧ s ≤ 5)

theorem positive_cells : ∀ t ∈ range 8, ∀ s ∈ range (t+1),
    0 < cost t s ↔ region t s := by
  unfold region
  decide +kernel

theorem separate {t s : ℕ} (ht : t < 8) (hs : s ≤ t) (h : 0 < cost t s) :
    ¬(s < 4 ∧ t-s < 4 ∧ s ≤ t-s+2 ∧ t-s ≤ s+2) := by
  have hc := (positive_cells t (mem_range.mpr ht) s (mem_range.mpr (Nat.lt_succ_of_le hs))).mp h
  unfold region at hc
  omega

end Erdos699.Peaks.Eight.Quint.Pencil.Outer
