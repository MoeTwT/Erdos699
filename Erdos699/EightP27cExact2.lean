module

public import Erdos699.EightP27cWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27cFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win2_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 26564 27901 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem win2_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 27901 29238 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem win2_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 29238 30575 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem win2_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 30575 31912 28892186357591 36 1176000 = true := by
  decide +kernel

private theorem win2_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 31912 33250 28892186357591 36 1176000 = true := by
  decide +kernel

theorem windows2 : Covered plus4 minus4 fees4 1 1 1 0 1 1 26564 33250 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win2_0)
      (Fast6.window_sound rates4 win2_1))
      (Packed.join
      (Fast6.window_sound rates4 win2_2)
      (Packed.join
      (Fast6.window_sound rates4 win2_3)
      (Fast6.window_sound rates4 win2_4))))

end Erdos699.Peaks.Eight.FourPoint.P27cFloor
