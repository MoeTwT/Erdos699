module

public import Erdos699.EightProfileSpeed
public import Erdos699.EightProfileRows
public import Erdos699.EightNext25Tree
import all Erdos699.EightProductTree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A separate bound on the length of a chain for each staggered cell

Thirteen inequalities used in the proof for 0413 are valid without any
placement assumption. Combine them with 22 further estimates.
For a surviving cell, the first sufficient chain length is checked by
integer exponentiation. The fallback of 29 uses the uniform 16/13 estimate.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ProfileSpeed
open Finset Nine Nine.Combine ProductTree ProfileCover

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

def firstBound (v : ℕ) : List ℕ → ℕ
  | [] => 29
  | k :: l => if 394*4000004^k ≤ v^k then k else firstBound v l

theorem firstBound_spec (v : ℕ) (l : List ℕ) :
    firstBound v l = 29 ∨ 394*4000004^(firstBound v l) ≤ v^(firstBound v l) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons k l ih =>
    rw [firstBound]
    split
    · exact Or.inr (by assumption)
    · exact ih

def steps (t : ℕ × ℕ × ℕ) :=
  firstBound (speed (reconstructed t)) [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28]

def selected : List ℕ := [21,7,174,14,19,6,58,50,45,43,16,40,13]

def lower (x : ℕ) := (x+3-482336)/4

def keep (t : ℕ × ℕ × ℕ) : Bool :=
  let x := (reconstructed t).map lower
  (selected.all fun i => decide ((fetch Ord0413.table i).value x < (fetch Ord0413.table i).C)) &&
    extra.all fun r => decide (r.value x < r.C)

def centers := allowedProfiles.filter fun t => keep t = true

theorem stays {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hv : Valid Ord0413.table (levels n) ∧ Valid extra (levels n)) :
    pairedProfile (levels n) ∈ centers := by
  apply mem_filter.mpr
  refine ⟨paired_profile_allowed hij hj hbad,?_⟩
  have hc := coord (paired_bounds hij hj hbad)
  have hl : ((reconstructed (pairedProfile (levels n))).map lower).LE (levels n) := by
    clear * - hc
    simp only [Quad.LE, Quad.map, cap, lower] at hc ⊢
    exact ⟨by omega,by omega,by omega,by omega⟩
  unfold keep
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · intro i _
    exact decide_eq_true (lt_of_le_of_lt (ProductTree.mono _ hl) (valid_fetch hv.1 i))
  · intro r hr
    exact decide_eq_true (lt_of_le_of_lt (ProductTree.mono _ hl) (hv.2 r hr))

theorem centers_card : centers.card = 463 := by decide +kernel

theorem total : (∑ t ∈ centers, steps t) = 7420 := by decide +kernel

end Erdos699.Peaks.Eight.ProfileSpeed
