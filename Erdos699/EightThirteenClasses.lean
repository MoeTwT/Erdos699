module

public import Erdos699.EightThirteen
public import Erdos699.EightOrders68

/-!
# The 24 placements left by the twelve-prime test

Each of the 24 permutations of 0,1,2,3 occurs in the 68-entry table.
All other entries require at least thirteen primes above seven.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def twelvePositions := placements68.filter fun w => decide (w.sum ≤ 6)

def initialFour (w : Quad) : Prop :=
  ({w.a,w.b,w.c,w.d} : Finset ℕ) = {0,1,2,3}

instance (w : Quad) : Decidable (initialFour w) := by unfold initialFour; infer_instance

theorem twelve_table :
    twelvePositions.length = 24 ∧ twelvePositions.Nodup ∧
    (placements68.filter (fun w => decide (7 ≤ w.sum))).length = 44 ∧
    ∀ w ∈ placements68, w.sum ≤ 6 ↔ initialFour w := by
  decide +kernel

theorem twelve_placement {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hc : ((n.choose 8).primeFactors.filter (fun p => 8 ≤ p)).card ≤ 12) :
    residues n 3 ∈ twelvePositions ∧ initialFour (residues n 3) := by
  have hp : residues n 3 ∈ placements68 := (cover68 hij hj hbad le_rfl (by decide)).2
  have hsum := PairMass.twelve_sum_le hij hj hbad
    (le_antisymm hc (twelve_large_primes hij hj hbad))
  exact ⟨List.mem_filter.mpr ⟨hp,decide_eq_true hsum⟩, (twelve_table.2.2.2 _ hp).mp hsum⟩

theorem thirteen_outside {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : ¬initialFour (residues n 3)) :
    13 ≤ ((n.choose 8).primeFactors.filter fun p => 8 ≤ p).card := by
  by_contra! h
  exact hr (twelve_placement hij hj hbad (Nat.le_of_lt_succ h)).2

end Erdos699.CyclicEight
