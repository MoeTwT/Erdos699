module

public import Erdos699.EightPrefixOrders

/-! # Simultaneous bounds for the four primes in three placements -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Residual
open Slots Nine Finset ShortSpan

set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))

include hij hj hbad

theorem prefix_orders_three (hr : Three.placement (residues n 3)) {p : ℕ}
    (hp : p ∈ indices 8) :
    prefixOrder j (slot n p) p = shared n j (slot n p) p ∧
    prefixOrder (n-j) (slot n p) p = shared n j (slot n p) p := by
  apply both_prefix_orders (mem_filter.mp hp).2 ((slot_lt n p).trans hij) hj (slot_dvd n p)
  have low := (sharp_score hij hj hbad hr).1
  have ht : (⟨1,1,1,1⟩ : Quad).LE (floor025 (residues n 3)) := by
    rcases hr with r|r|r <;> rw [r] <;> decide
  have split : ∀ a ∈ indices 8, a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 7 := by decide +kernel
  have he : 0 < effective n j (slot n p) p := by
    rcases split p hp with rfl|rfl|rfl|rfl
    · exact ht.1.trans low.1
    · exact ht.2.1.trans low.2.1
    · exact ht.2.2.1.trans low.2.2.1
    exact ht.2.2.2.trans low.2.2.2
  have hl := part_lower he
  by_contra! h
  rw [part, remainderPow, Nat.sub_eq_zero_of_le h, pow_zero, one_pow] at hl
  exact (Nat.one_le_pow _ n (by omega)).not_gt hl

/-- Choose the side independently at each prime. -/
theorem prefix_product_three (hr : Three.placement (residues n 3)) {x : ℕ → ℕ}
    (hx : ∀ p ∈ indices 8, x p = j ∨ x p = n-j) :
    (∏ p ∈ indices 8, p ^ prefixOrder (x p) (slot n p) p) = sharedMass n j := by
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨ha,hb⟩ := prefix_orders_three hij hj hbad hr hp
  unfold sharedPower
  rcases hx p hp with h|h
  · rw [h, ha]
  rw [h, hb]

theorem prefix_product5102 (hr : residues n 3 = ⟨5,1,0,2⟩) {x : ℕ → ℕ}
    (hx : ∀ p ∈ indices 8, x p = j ∨ x p = n-j) :
    (∏ p ∈ indices 8, p ^ prefixOrder (x p) (slot n p) p) ^ 1000000 < n^83342 := by
  rw [prefix_product_three hij hj hbad (Or.inr (Or.inl hr)) hx]
  exact (column_high5102 hij hj hbad hr).2.1

end Erdos699.Peaks.Eight.Residual
