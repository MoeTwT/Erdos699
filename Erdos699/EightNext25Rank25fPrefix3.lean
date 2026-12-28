module

public import Erdos699.EightNext25Rank25fSlices
public import Erdos699.EightNext25Rank25fCellsDataPart3
public import Erdos699.EightNext25Rank25fWeights

/-!
# Compare the rank allowance with the factorial floors
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem prefix3_check :
    RankSlice.prefixCheck Cell.z plus4 minus4 fees4 cells3 3794 35 1176000 scale = true := by
  decide +kernel

theorem prefix3_sound :
    RankSlice.Checked Cell.z plus4 minus4 fees4 3794 cells3 :=
  RankSlice.prefix_sound Cell.z (slice_bound cells3_check) prefix3_check

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
