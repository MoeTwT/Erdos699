module

public import Erdos699.EightP27bWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win7_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 50844 52195 14502108001305 36 1171792 = true := by
  decide +kernel

private theorem win7_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 52195 53546 14502108001305 36 1171792 = true := by
  decide +kernel

private theorem win7_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 53546 54897 14502108001305 36 1171792 = true := by
  decide +kernel

private theorem win7_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 54897 56248 14502108001305 36 1171792 = true := by
  decide +kernel

private theorem win7_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 56248 57600 14502108001305 36 1171792 = true := by
  decide +kernel

theorem windows7 : Covered plus4 minus4 fees4 1 1 1 0 1 1 50844 57600 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win7_0)
      (Fast6.window_sound rates4 win7_1))
      (Packed.join
      (Fast6.window_sound rates4 win7_2)
      (Packed.join
      (Fast6.window_sound rates4 win7_3)
      (Fast6.window_sound rates4 win7_4))))

end Erdos699.Peaks.Eight.FourPoint.P27bFloor
