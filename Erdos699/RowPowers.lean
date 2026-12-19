module

public import Erdos699.RowCheck

/-!
# Forced high valuations at the first position

The supporting finite calculation enumerates rational slopes and
divisors of explicit constants. It does not bound the row in advance.
-/

@[expose] public section

namespace Erdos699.Row

set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

private def list4 : List Digit :=
  [(5,1,2),(5,1,4),(11,1,2),(13,1,1),(71,1,1)]

private def list5 : List Digit :=
  [(5,2,1),(5,2,2),(5,2,3),(7,1,1),(7,1,2),(7,1,3),(7,1,4),
    (11,1,2),(31,1,1),(43,1,2)]

private theorem check4 : check 4 4 3 list4 = true := by decide +kernel
private theorem check5 : check 5 3 2 list5 = true := by decide +kernel

theorem four {n j : ℕ} (hij : 4 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (n.choose 4) (n.choose j)) :
    32 ∣ n ∨ 81 ∣ n :=
  sound (.inl rfl) hij hj hbad check4

theorem five {n j : ℕ} (hij : 5 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.gcd (n.choose 5) (n.choose j)) :
    16 ∣ n ∨ 27 ∣ n :=
  sound (.inr rfl) hij hj hbad check5

end Erdos699.Row
