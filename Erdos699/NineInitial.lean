module

public import Erdos699.NineColumns
public import Erdos699.NineLargeSound
public import Erdos699.NineLargeBand1
public import Erdos699.NineLargeBand2
public import Erdos699.NineLargeBand3
public import Erdos699.NineLargeBand4
public import Erdos699.NineLargeBand5
public import Erdos699.NineLargeBand6
public import Erdos699.NineLargeBand7
public import Erdos699.NineLargeBand8
public import Erdos699.NineLargeBand9
public import Erdos699.NineLargeBand10
public import Erdos699.NineLargeBand11
public import Erdos699.NineLargeBand12
public import Erdos699.NineLargeBand13
public import Erdos699.NineLargeBand14
public import Erdos699.NineLargeBand15

/-! The ninth column below 2^100000000. -/

@[expose] public section
namespace Erdos699
open Peaks.NineLarge

private theorem nine_intervals : Chain 8192 100000000 :=
  (.join (.join (.join chain1 (.join chain2 chain3)) (.join (.join chain4 chain5) (.join chain6 chain7))) (.join (.join (.join chain8 chain9) (.join chain10 chain11)) (.join (.join chain12 chain13) (.join chain14 chain15))))

set_option exponentiation.threshold 1000000000 in
theorem nine_initial {n j : ℕ} (hij : 9 < j) (hj : j ≤ n / 2) (hn : n < 2^100000000) :
    ∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j) := by
  rcases lt_or_ge n (2^8192) with hu | hu
  · exact nine_fourteen_initial (Or.inl rfl) hij hj hu
  have h : 32768 ≤ n := le_trans (by decide +kernel) hu
  apply Peaks.NineCRT.of_total_bound (Or.inl rfl) h _ hij hj
  rw [one_mul, show 3*(Peaks.indices 9).card - Peaks.NineCRT.cost 9 = 8 by decide +kernel]
  exact nine_intervals.bound (le_trans (by decide) h) hu hn

end Erdos699
