module

public import Erdos699.TenBand1
public import Erdos699.TenBand2
public import Erdos699.TenBand3
public import Erdos699.TenBand4
public import Erdos699.TenBand5
public import Erdos699.TenBand6
public import Erdos699.TenBand7
public import Erdos699.TenBand8
public import Erdos699.TenBand9
public import Erdos699.TenBand10

/-! Joining all dyadic blocks without a gap. -/

@[expose] public section
namespace Erdos699.Peaks.TenCRT

set_option exponentiation.threshold 3000000

theorem middle {n i j d c : ℕ} {ps : List ℕ} (hi : j ≤ i) (ht : (j,d,c,ps) ∈ tiers)
    (ha : 8192 ≤ n) (hb : n < 2^524288) :
    (2^c * total n i)^3 ≤ n ^ (3*(indices i).card - d) := by
  have hn : 34 ≤ n := by omega
  rcases lt_or_ge n (2^227) with h | h227
  · exact part1 hi ht hn ha h
  rcases lt_or_ge n (2^5860) with h | h5860
  · exact part2 hi ht hn h227 h
  rcases lt_or_ge n (2^25840) with h | h25840
  · exact part3 hi ht hn h5860 h
  rcases lt_or_ge n (2^73025) with h | h73025
  · exact part4 hi ht hn h25840 h
  rcases lt_or_ge n (2^153375) with h | h153375
  · exact part5 hi ht hn h73025 h
  rcases lt_or_ge n (2^239401) with h | h239401
  · exact part6 hi ht hn h153375 h
  rcases lt_or_ge n (2^322137) with h | h322137
  · exact part7 hi ht hn h239401 h
  rcases lt_or_ge n (2^433466) with h | h433466
  · exact part8 hi ht hn h322137 h
  rcases lt_or_ge n (2^502820) with h | h502820
  · exact part9 hi ht hn h433466 h
  exact part10 hi ht hn h502820 hb

end Erdos699.Peaks.TenCRT
