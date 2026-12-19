module

public import Erdos699.SlotBand1
public import Erdos699.SlotBand2
public import Erdos699.SlotBand3
public import Erdos699.SlotBand4
public import Erdos699.SlotBand5
public import Erdos699.SlotBand6
public import Erdos699.SlotBand7

/-! Joining all dyadic blocks without a gap. -/

@[expose] public section
namespace Erdos699.Peaks.SlotCRT

set_option exponentiation.threshold 1000000

theorem middle {n i j d c : ℕ} {ps : List ℕ} (hi : j ≤ i) (ht : (j,d,c,ps) ∈ tiers)
    (ha : 16384 ≤ n) (hb : n < 2^147456) :
    (2^c * total n i)^3 ≤ n ^ (3*(indices i).card - d) := by
  have hn : 34 ≤ n := by omega
  rcases lt_or_ge n (2^116) with h | h116
  · exact part1 hi ht hn ha h
  rcases lt_or_ge n (2^1590) with h | h1590
  · exact part2 hi ht hn h116 h
  rcases lt_or_ge n (2^13651) with h | h13651
  · exact part3 hi ht hn h1590 h
  rcases lt_or_ge n (2^36849) with h | h36849
  · exact part4 hi ht hn h13651 h
  rcases lt_or_ge n (2^71439) with h | h71439
  · exact part5 hi ht hn h36849 h
  rcases lt_or_ge n (2^117375) with h | h117375
  · exact part6 hi ht hn h71439 h
  exact part7 hi ht hn h117375 hb

end Erdos699.Peaks.SlotCRT
