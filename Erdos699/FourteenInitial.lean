module

public import Erdos699.NineColumns
public import Erdos699.FourteenSound
public import Erdos699.FourteenBand1
public import Erdos699.FourteenBand2
public import Erdos699.FourteenBand3
public import Erdos699.FourteenBand4
public import Erdos699.FourteenBand5
public import Erdos699.FourteenBand6
public import Erdos699.FourteenBand7

/-! The fourteenth column below 2^50000000. -/

@[expose] public section
namespace Erdos699
open Peaks.FourteenCRT

private theorem fourteen_intervals : Chain 8192 50000000 :=
  .join (.join (.join chain1 chain2) (.join chain3 chain4))
    (.join (.join chain5 chain6) chain7)

set_option exponentiation.threshold 1000000000 in
theorem fourteen_initial {n j : ℕ} (hij : 14 < j) (hj : j ≤ n / 2) (hn : n < 2^50000000) :
    ∃ p : ℕ, p.Prime ∧ 14 ≤ p ∧ p ∣ Nat.gcd (n.choose 14) (n.choose j) := by
  rcases lt_or_ge n (2^8192) with hu | hu
  · exact nine_fourteen_initial (Or.inr rfl) hij hj hu
  have h : 32768 ≤ n := le_trans (by decide +kernel) hu
  apply Peaks.NineCRT.of_total_bound (Or.inr rfl) h _ hij hj
  rw [one_mul, show 3*(Peaks.indices 14).card - Peaks.NineCRT.cost 14 = 13 by decide +kernel]
  exact fourteen_intervals.bound (le_trans (by decide) h) hu hn

end Erdos699
