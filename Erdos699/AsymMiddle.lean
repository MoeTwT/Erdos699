module

public import Erdos699.AsymBand1
public import Erdos699.AsymBand2
public import Erdos699.AsymBand3
public import Erdos699.AsymBand4
public import Erdos699.AsymBand5
public import Erdos699.AsymBand6

/-! Joining all dyadic blocks without a gap. -/

@[expose] public section
namespace Erdos699.Peaks.AsymCRT

set_option exponentiation.threshold 100000

theorem middle {n i j d c : ℕ} {ps : List ℕ} (hi : j ≤ i) (ht : (j,d,c,ps) ∈ tiers)
    (ha : 8192 ≤ n) (hb : n < 2^32768) :
    (2^c * total n i)^3 ≤ n ^ (3*(indices i).card - d) := by
  have hn : 34 ≤ n := by omega
  rcases lt_or_ge n (2^31) with h | h31
  · exact part1 hi ht hn ha h
  rcases lt_or_ge n (2^105) with h | h105
  · exact part2 hi ht hn h31 h
  rcases lt_or_ge n (2^537) with h | h537
  · exact part3 hi ht hn h105 h
  rcases lt_or_ge n (2^2761) with h | h2761
  · exact part4 hi ht hn h537 h
  rcases lt_or_ge n (2^14239) with h | h14239
  · exact part5 hi ht hn h2761 h
  exact part6 hi ht hn h14239 hb

end Erdos699.Peaks.AsymCRT
