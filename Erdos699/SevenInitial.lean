module

public import Erdos699.SevenEarly
public import Erdos699.SevenBand1
public import Erdos699.SevenBand2
public import Erdos699.SevenBand3

/-!
# The seventh column below the Padé cutoff

Short intervals use explicit common primes or direct caps on the three
prime powers. From 65536 onwards the three groups of CRT certificates
give the same strict comparison, including at the two joining endpoints.
-/

@[expose] public section
namespace Erdos699

open Peaks.SevenCRT

set_option exponentiation.threshold 3000000

/-- Initial segment of the seventh column. -/
theorem seven_initial_1024 {n j : ℕ} (hij : 7 < j) (hj : j ≤ n / 2) (hn : n < 2^1024) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) := by
  rcases lt_or_ge n 65536 with h | h
  · exact SevenEarly.early hij hj h
  exact compare_middle rfl (by omega) (part1 h hn) hij hj

/-- Every row below the starting point of the infinite-range estimates. -/
theorem seven_initial {n j : ℕ} (hij : 7 < j) (hj : j ≤ n / 2) (hn : n < 2^524288) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) := by
  rcases lt_or_ge n (2^1024) with h | h
  · exact seven_initial_1024 hij hj h
  have hn' : 8192 ≤ n := le_trans (by decide +kernel) h
  rcases lt_or_ge n (2^32768) with h' | h'
  · exact compare_middle rfl hn' (part2 h h') hij hj
  exact compare_middle rfl hn' (part3 h' hn) hij hj

end Erdos699
