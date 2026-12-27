module

public import Erdos699.EightLastDivisor
public import Erdos699.EightUnoccupied

/-!
# The last entry needs two different prime factors above seven

The result for unoccupied positions now applies to a fixed entry of every
exceptional interval. No case distinction on the residue table is required.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight

theorem last_two_primes {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    1 < ((n-7).primeFactors.filter fun p => 8 ≤ p).card := by
  have hs := no_last_position hi hij hj hbad (le_refl 3) (by decide)
  obtain rfl := failure_ge_seven hi hij hj hbad
  apply unoccupied_two hij hj hbad (by decide)
  change n % 8 ≤ 6 ∧ n % 27 ≤ 6 ∧ n % 125 ≤ 6 ∧ n % 343 ≤ 6 at hs
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem last_few_primes_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hc : ((n-7).primeFactors.filter fun p => 8 ≤ p).card ≤ 1) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  exact (last_two_primes hi hij hj hbad).not_ge hc

end Erdos699.CyclicEight
