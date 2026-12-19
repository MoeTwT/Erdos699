module

public import Erdos699.RowSixCheck

/-! Forced valuations of n in columns six and seven. -/

@[expose] public section
namespace Erdos699.Row

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private def list6 : List Digit := [(7,1,1),(7,1,2),(7,1,3),(7,1,5)]
private def list7 : List Digit := [(7,2,1),(7,2,2),(11,1,1),(11,1,3)]

private theorem check6 : Six.check 6 2 2 1 list6 = true := by decide +kernel
private theorem check7 : Six.check 7 1 1 1 list7 = true := by decide +kernel

theorem six {n j : ℕ} (hij : 6 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 6 ≤ p ∧ p ∣ Nat.gcd (n.choose 6) (n.choose j)) :
    8 ∣ n ∨ 27 ∣ n ∨ 25 ∣ n :=
  Six.sound (.inl rfl) hij hj hbad check6

theorem seven {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j)) :
    4 ∣ n ∨ 9 ∣ n ∨ 25 ∣ n :=
  Six.sound (.inr rfl) hij hj hbad check7

end Erdos699.Row
