module

public import Erdos699.NineLocations
public import Erdos699.NineCase0312

/-!
# The ninth column of Erdős problem 699

In a counterexample every choice of maximizing slots has order (0,3,1,2).
The final case certificate rules out that order for the same choice of slots.
-/

@[expose] public section
namespace Erdos699
open Peaks.Nine Peaks.Slots

theorem column_nine {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) :
    ∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j) := by
  by_contra hbad
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 9) n p
  have hP := nine_location_exact (nine_locations hij hj hbad) ht hd
  exact Portfolio.exclude0312 hij hj ht hd hbad (nine_restrictions hij hj hbad) hP

end Erdos699
