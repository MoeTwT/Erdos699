module

public import Erdos699.EightOrders68
public import Erdos699.EightConicSieve

/-!
# The five free row sets at index eight

For each possible set and each ordered choice of two rows, the two
remaining rows can be chosen in one of the orders checked by the sieve.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Conic025
open Finset Nine CyclicEight

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

def freeSet (q : Quad) : Finset ℕ := range 8 \ {q.a,q.b,q.c,q.d}

def layouts : List (Finset ℕ) :=
  [{2,5,6,7},{3,4,5,7},{3,4,6,7},{3,5,6,7},{4,5,6,7}]

private theorem placement_sets : ∀ q ∈ placements68, freeSet q ∈ layouts := by
  decide +kernel

private theorem layout_orders : ∀ S ∈ layouts, S.card = 4 ∧
    ∀ t ∈ S, ∀ u ∈ S, t < u → ∃ v ∈ S, ∃ w ∈ S, t ≠ v ∧ u ≠ v ∧ (t,u,v,w) ∈ orders := by
  decide +kernel

theorem free_orders {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    let S := freeSet (residues n 3)
    S.card = 4 ∧ ∀ t ∈ S, ∀ u ∈ S, t < u →
      ∃ v ∈ S, ∃ w ∈ S, t ≠ v ∧ u ≠ v ∧ (t,u,v,w) ∈ orders :=
  layout_orders _ (placement_sets _ (cover68 hij hj hbad le_rfl (by decide)).2)

theorem mem_freeSet {n t : ℕ} (ht : t ∈ freeSet (residues n 3)) :
    t < 8 ∧ t ∉ ({n%8,n%27,n%125,n%343} : Finset ℕ) :=
  ⟨mem_range.mp (mem_sdiff.mp ht).1,(mem_sdiff.mp ht).2⟩

end Erdos699.Peaks.Eight.Conic025
