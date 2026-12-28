module

public import Erdos699.EightNext25Rank25bSlices
public import Erdos699.EightNext25Rank25bCellsDataPart20
public import Erdos699.EightNext25Rank25bWeights

/-!
# Compare the rank allowance with the factorial floors
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem prefix20_check :
    RankSlice.prefixCheck Cell.z plus4 minus4 fees4 cells20 23523 36 1176000 scale = true := by
  decide +kernel

theorem prefix20_sound :
    RankSlice.Checked Cell.z plus4 minus4 fees4 23523 cells20 :=
  RankSlice.prefix_sound Cell.z (slice_bound cells20_check) prefix20_check

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
