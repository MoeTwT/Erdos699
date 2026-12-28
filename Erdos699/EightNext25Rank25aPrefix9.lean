module

public import Erdos699.EightNext25Rank25aSlices
public import Erdos699.EightNext25Rank25aCellsDataPart9
public import Erdos699.EightNext25Rank25aWeights

/-!
# Compare the rank allowance with the factorial floors
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25aFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem prefix9_check :
    RankSlice.prefixCheck Cell.z plus4 minus4 fees4 cells9 10461 35 1176000 scale = true := by
  decide +kernel

theorem prefix9_sound :
    RankSlice.Checked Cell.z plus4 minus4 fees4 10461 cells9 :=
  RankSlice.prefix_sound Cell.z (slice_bound cells9_check) prefix9_check

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25aFloor
