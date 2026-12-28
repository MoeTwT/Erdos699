module

public import Erdos699.EightNext25Conditional
public import Erdos699.EightNext25Six
public import Erdos699.EightNext25PairRealPrices
public import Erdos699.EightNext25Rank25aRank
public import Erdos699.EightNext25Rank25bRank
public import Erdos699.EightNext25Rank25cRank
public import Erdos699.EightNext25Rank25dRank
public import Erdos699.EightNext25Rank25eRank
public import Erdos699.EightNext25Rank25fRank
public import Erdos699.EightNext25Rank23gRank
public import Erdos699.EightNext25Rank27eRank
public import Erdos699.EightNext25Rank27fRank
public import Erdos699.EightNext25Rank23hRank
public import Erdos699.EightNext25Rank27gRank

/-!
# The order 0413 and its entire progression

The six new estimates at the poles 0,125,128 and the five additional
estimates at 0,7,8 or 0,8,9 use the same rank products as their bounds
on the real absolute values. All eleven lower estimates enter explicitly.
-/

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded
open Nine FourPoint

theorem ranks0413 : Ranks :=
  ⟨@Next25Rank25aFloor.uniform_rank, @Next25Rank25bFloor.uniform_rank,
   @Next25Rank25cFloor.uniform_rank, @Next25Rank25dFloor.uniform_rank,
   @Next25Rank25eFloor.uniform_rank, @Next25Rank25fFloor.uniform_rank⟩

theorem remainingPrices {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    Ord0413.OtherPrices (levels n) :=
  otherPrices (@Next25Rank23gFloor.uniform_rank) (@Next25Rank27eFloor.uniform_rank)
    (@Next25Rank27fFloor.uniform_rank) (@Next25Rank23hFloor.uniform_rank)
    (@Next25Rank27gFloor.uniform_rank) hin

end Erdos699.Peaks.Eight.Hk.Next25.Rounded

namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Eight.Hk.Next25.Rounded

theorem order0413 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hr : residues n 3 = ⟨0,4,1,3⟩) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) :=
  order0413_of_prices hij hj hr (fun hin => remainingPrices hin)
    (fun hin => prices_of_ranks ranks0413 hin)

theorem progression0413 {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : n % 9261000 = 5217376) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  progression0413_of_prices hi hij hj hr (fun hin => remainingPrices hin)
    (fun hin => prices_of_ranks ranks0413 hin)

end Erdos699.CyclicEight
