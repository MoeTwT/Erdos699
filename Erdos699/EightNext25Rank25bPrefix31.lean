module

public import Erdos699.EightNext25Rank25bSlices
public import Erdos699.EightNext25Rank25bCellsDataPart31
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

private theorem prefix31_check :
    RankSlice.prefixCheck Cell.z plus4 minus4 fees4 cells31 37037 36 1176000 scale = true := by
  decide +kernel

theorem prefix31_sound :
    RankSlice.Checked Cell.z plus4 minus4 fees4 37037 cells31 :=
  RankSlice.prefix_sound Cell.z (slice_bound cells31_check) prefix31_check

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
