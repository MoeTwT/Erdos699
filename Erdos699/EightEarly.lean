module

public import Erdos699.EightEarlyShort
public import Erdos699.EightEarlyBand1
public import Erdos699.EightEarlyBand2
public import Erdos699.EightEarlyBand3
public import Erdos699.EightEarlySound
public import Erdos699.EightEarlyLarge1
public import Erdos699.EightEarlyLarge2
public import Erdos699.EightEarlyLarge3
public import Erdos699.EightEarlyLarge4
public import Erdos699.EightEarlyLarge5
public import Erdos699.EightEarlyLarge6
public import Erdos699.EightEarlyLarge7
public import Erdos699.EightEarlyLarge8
public import Erdos699.EightEarlyLarge9
public import Erdos699.EightEarlyLarge10
public import Erdos699.EightEarlyLarge11
public import Erdos699.EightEarlyLarge12
public import Erdos699.EightEarlyLarge13
public import Erdos699.EightEarlyLarge14
public import Erdos699.EightEarlyLarge15
public import Erdos699.EightEarlyLarge16
public import Erdos699.EightEarlyLarge17
public import Erdos699.NineInitial
import all Erdos699.NineInitial

/-! The eighth column below 2^100000000. -/

@[expose] public section
namespace Erdos699
open Peaks.EightLarge

set_option exponentiation.threshold 1000000000

private theorem eight_intervals : Chain 8192 100000000 :=
  (.join (.join (.join (.join chain1
    chain2)
    (.join chain3
    chain4))
    (.join (.join chain5
    chain6)
    (.join chain7
    chain8)))
    (.join (.join (.join chain9
    chain10)
    (.join chain11
    chain12))
    (.join (.join chain13
    chain14)
    (.join chain15
    (.join chain16
    chain17)))))

theorem eight_initial_8192 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n / 2) (hn : n < 2^8192) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  rcases lt_or_ge n (2^17) with h | h
  · exact EightEarlyShort.early hij hj h
  apply Peaks.EightCRT.compare_middle (le_trans (by decide) h) _ hij hj
  rcases lt_or_ge n (2^64) with h' | h'
  · exact Peaks.EightCRT.part1 h h'
  rcases lt_or_ge n (2^512) with h'' | h''
  · exact Peaks.EightCRT.part2 h' h''
  exact Peaks.EightCRT.part3 h'' hn

theorem eight_initial {n j : ℕ} (hij : 8 < j) (hj : j ≤ n / 2) (hn : n < 2^100000000) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  rcases lt_or_ge n (2^8192) with h | h
  · exact eight_initial_8192 hij hj h
  have hn' : 8192 ≤ n := le_trans (by decide +kernel) h
  apply Peaks.EightCRT.compare_middle hn' _ hij hj
  exact bound_same nine_intervals eight_intervals (le_trans (by decide) hn') h hn (by decide)

end Erdos699
