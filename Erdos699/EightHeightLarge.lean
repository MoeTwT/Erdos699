module

public import Erdos699.EightHeightBand588
public import Erdos699.EightHeightBand690
public import Erdos699.EightHeightBand810
public import Erdos699.EightHeightBand950
public import Erdos699.EightHeightBand1100
public import Erdos699.Eight025Height
import all Erdos699.Eight025Height

/-!
# Raising the row lower bound for four placements

Every step applies a modular inverse certificate to the powers of
two and three. The thresholds use the same level bounds as the
first chain, and the conclusion holds for unbounded row indices.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine OrdThree

set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2000000000

theorem high_height_large {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : highPlacement (residues n 3)) : 2^1100000000 ≤ n := by
  have h500 := high_height hij hj hbad hr
  have hx := high_levels hij hj hbad hr
  have h2 := hx.1
  have h3 := (by decide : 590000 ≤ 599000).trans hx.2.1
  have hn : 14 ≤ n := by clear h500; omega
  have h588 := lift_pair hn h2 h3 h500 (by decide) pair_500_588
  have h690 := lift_pair hn h2 h3 h588 (by decide) pair_588_690
  have h810 := lift_pair hn h2 h3 h690 (by decide) pair_690_810
  have h950 := lift_pair hn h2 h3 h810 (by decide) pair_810_950
  exact lift_pair hn h2 h3 h950 (by decide) pair_950_1100

end Erdos699.CyclicEight
