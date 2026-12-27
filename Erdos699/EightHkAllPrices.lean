module

public import Erdos699.EightHkPrices0431
public import Erdos699.EightHk25Inputs
public import Erdos699.EightFreshRows25
public import Erdos699.EightHkFull1340
public import Erdos699.EightP23fRank
public import Erdos699.EightP23eRank
public import Erdos699.EightP27dRank

/-!
# Simultaneous bounds for the three decision trees
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Hk
open Nine FourPoint

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 1000000000

theorem pair_bounds {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    Ord0431.Pairs.Bounds n :=
  ⟨Ord0431.Pairs.bound0 hin.large hin.hn14,
   Ord0431.Pairs.bound1 hin.large hin.hn14,
   Ord0431.Pairs.bound2 hin.large hin.hn14,
   Ord0431.Pairs.bound3 hin.large hin.hn14,
   Ord0431.Pairs.bound4 hin.large hin.hn14,
   Ord0431.Pairs.bound5 hin.large hin.hn14,
   Ord0431.Pairs.bound6 hin.large hin.hn14,
   Ord0431.Pairs.bound7 hin.large hin.hn14,
   Ord0431.Pairs.bound8 hin.large hin.hn14,
   Ord0431.Pairs.bound9 hin.large hin.hn14,
   Ord0431.Pairs.bound10 hin.large hin.hn14,
   Ord0431.Pairs.bound11 hin.large hin.hn14,
   Ord0431.Pairs.bound12 hin.large hin.hn14,
   Ord0431.Pairs.bound13 hin.large hin.hn14,
   Ord0431.Pairs.bound14 hin.large hin.hn14,
   Ord0431.Pairs.bound15 hin.large hin.hn14⟩

theorem pole_prices {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    PolePrices (levels n) :=
  ⟨Ord1340.price23b P23bFloor.uniform_rank (by decide) hin,
   Ord1340.price27a P27aFloor.uniform_rank (by decide) hin,
   Ord1340.price27b P27bFloor.uniform_rank (by decide) hin,
   Ord1340.price27c P27cFloor.uniform_rank (by decide) hin,
   price23f P23fFloor.uniform_rank (by decide) hin,
   price23e P23eFloor.uniform_rank (by decide) hin,
   price27d P27dFloor.uniform_rank (by decide) hin⟩

end Erdos699.Peaks.Eight.Hk
