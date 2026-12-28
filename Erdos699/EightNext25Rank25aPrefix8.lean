module

public import Erdos699.EightNext25Rank25aSlices
public import Erdos699.EightNext25Rank25aCellsDataPart8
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

private theorem prefix8_check :
    RankSlice.prefixCheck Cell.z plus4 minus4 fees4 cells8 9303 35 1176000 scale = true := by
  decide +kernel

theorem prefix8_sound :
    RankSlice.Checked Cell.z plus4 minus4 fees4 9303 cells8 :=
  RankSlice.prefix_sound Cell.z (slice_bound cells8_check) prefix8_check

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25aFloor
