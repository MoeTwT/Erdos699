module

public import Erdos699.RowEightCheck

/-! A square divisor supported on a prime smaller than eight. -/

@[expose] public section
namespace Erdos699.Row

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private def list8 : List Digit :=
  [(11,1,1),(11,1,2),(11,1,3),(13,1,1),(17,1,1),(17,1,2)]

private theorem check8 : Eight.check list8 = true := by decide +kernel

theorem eight {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    4 ∣ n ∨ 9 ∣ n ∨ 25 ∣ n ∨ 49 ∣ n := by
  by_contra! h
  exact Eight.sound hij hj hbad check8 h

end Erdos699.Row
