module

public import Erdos699.EightTwinBase

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Twin
open Finset Slots Nine Solo ShortSpan TwentyThree Geo
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

theorem coverage : ∀ a ∈ powersetCard 2 (range 3), ∀ b ∈ powersetCard 1 (range 6),
    covers a b := by
  decide +kernel

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Twin
