module

public import Erdos699.EightNext25Other
public import Erdos699.EightNext25PairReal23_0
public import Erdos699.EightNext25PairReal27_1
public import Erdos699.EightNext25PairReal27_3
public import Erdos699.EightNext25PairReal23_4
public import Erdos699.EightNext25PairReal27_5

/-!
# The five further pair prices at 0413

Each numerator estimate is exposed as an explicit hypothesis. The five
real estimates and all conversions to prices are unconditional lemmas.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded
open Nine

set_option Elab.async false
set_option maxHeartbeats 1200000

theorem otherPrices {n : ℕ} {w : Quad}
    (h23_0 : PairRank 2296 0 4648 3056 346 4226 78400)
    (h27_1 : PairRank 2206 3687 4107 0 545 4563 102500)
    (h27_3 : PairRank 2121 3828 4051 0 347 4411 129000)
    (h23_4 : PairRank 2262 0 4568 3170 267 4168 85700)
    (h27_5 : PairRank 2155 3765 4080 0 455 4477 114450)
    (hin : JointSlots.Input n w) : Ord0413.OtherPrices (levels n) :=
  ⟨price23_0 h23_0 hin,price27_1 h27_1 hin,price27_3 h27_3 hin,
   price23_4 h23_4 hin,price27_5 h27_5 hin⟩

end Erdos699.Peaks.Eight.Hk.Next25.Rounded
