module

public import Erdos699.EightOrd0143First
public import Erdos699.EightHkAllPrices

/-!
# Unconditional upper bounds for the order 0143
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143
open Nine

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 1000000000

theorem valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    ProductTree.Valid table (levels n) :=
  valid_given hin (Hk.pair_bounds hin) (Hk.pole_prices hin)

theorem upper_at {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    Quad.dot ⟨145,131,61,78⟩ (levels n) < 303998000 :=
  upper (valid hin) (levels_max (le_trans (by decide) hin.hn14))

end Erdos699.Peaks.Eight.Ord0143
