module

public import Erdos699.EightProfileChains
public import Erdos699.EightNext25Finish

/-!
# At most 7420 exceptional rows for all indices from seven onwards

The row estimates used for the order 0413 also apply to every other
placement. Here the four positions are chosen independently.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ProfileSpeed
open Slots Nine ProductTree Hk Hk.Next25.Rounded

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem table_of_failure {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    Valid Ord0413.table (levels n) ∧ Valid extra (levels n) := by
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 8) n p
  have hs : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  refine ⟨?_,extra_valid hin⟩
  exact Ord0413.valid_given (Ord0413.legacy_valid hin (pair_bounds hin)) (pole_prices hin)
    (remainingPrices hin) (prices_of_ranks ranks0413 hin)

theorem count {s : Finset ℕ}
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 7420 := by
  refine count_of_table ?_ hbad
  intro n hn
  obtain ⟨j,hij,hj,h⟩ := hbad n hn
  exact table_of_failure hij hj h

theorem count_ge_seven {s : Finset ℕ}
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 7420 := by
  apply count
  intro n hn
  obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
  obtain rfl := failure_ge_seven hi hij hj h
  exact ⟨j,hij,hj,h⟩

end Erdos699.Peaks.Eight.ProfileSpeed
