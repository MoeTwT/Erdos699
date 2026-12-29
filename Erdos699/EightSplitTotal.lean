module

public import Erdos699.EightSplitProfile
public import Erdos699.EightSpanTotal

/-! # Sum of the row and column bounds over all retained cells -/

@[expose] public section
namespace Erdos699.Peaks.Eight.SplitSieve
open Finset

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000

theorem profile_total :
    (∑ t ∈ Centered.reduced, profileCap t * Span.Jets.cost t) = 127283 := by
  decide +kernel

end Erdos699.Peaks.Eight.SplitSieve
