module

public import Erdos699.FourteenInitial
public import Erdos699.FourteenFinish
public import Erdos699.FourteenCover
public import Erdos699.FourteenEdgeProof

/-!
# The fourteenth column of Erdős problem 699

Above the finite range, the weighted levels have sum at most 305990000.
The interpolation lower bound needs at least 306000000 before the fixed
factor is accounted for. The height of the row absorbs that factor.
-/

@[expose] public section
namespace Erdos699
open Peaks.Slots Peaks.Fourteen

set_option exponentiation.threshold 1000000000 in
theorem column_fourteen {n j : ℕ} (hij : 14 < j) (hj : j ≤ n/2) :
    ∃ p : ℕ, p.Prime ∧ 14 ≤ p ∧ p ∣ Nat.gcd (n.choose 14) (n.choose j) := by
  rcases lt_or_ge n (2^50000000) with hn | hn
  · exact fourteen_initial hij hj hn
  by_contra hbad
  have hn14 : 14 ≤ n := by clear hn; omega
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 14) n p
  have hu := by_edges hn14 ht hd (edges_hold hn hn14)
  have hl := Plasma.bound hij hj ht hd hbad
  exact high_of_weight hn hn14 (by decide +kernel) hu hl

end Erdos699
