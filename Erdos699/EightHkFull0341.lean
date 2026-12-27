module

public import Erdos699.EightOrd0341First
public import Erdos699.EightHkAllPrices

/-!
# Unconditional upper bounds for the order 0341
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341
open Nine

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 1000000000

theorem valid {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    ProductTree.Valid table (levels n) :=
  valid_given hin (Hk.pair_bounds hin) (Hk.pole_prices hin)

theorem upper_at {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    Quad.dot ⟨109,67,53,111⟩ (levels n) < 246998000 ∨
    Quad.dot ⟨75,34,26,52⟩ (levels n) < 136998000 ∨
    Quad.dot ⟨90,46,37,77⟩ (levels n) < 182998000 :=
  upper (valid hin) (levels_max (le_trans (by decide) hin.hn14))

end Erdos699.Peaks.Eight.Ord0341
