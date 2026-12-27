module

public import Erdos699.EightEqWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.EqualFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win7_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 49946 51288 17763564664497 33 162027 = true := by
  decide +kernel

private theorem win7_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 51288 52631 17763564664497 33 162027 = true := by
  decide +kernel

private theorem win7_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 52631 53973 17763564664497 34 162027 = true := by
  decide +kernel

private theorem win7_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 53973 55316 17763564664497 34 162027 = true := by
  decide +kernel

private theorem win7_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 55316 56659 17763564664497 34 162027 = true := by
  decide +kernel

theorem windows7 : Covered plus4 minus4 fees4 1 1 1 0 1 1 49946 56659 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win7_0)
      (Fast6.window_sound rates4 win7_1))
      (Packed.join
      (Fast6.window_sound rates4 win7_2)
      (Packed.join
      (Fast6.window_sound rates4 win7_3)
      (Fast6.window_sound rates4 win7_4))))

end Erdos699.Peaks.Eight.FourPoint.EqualFloor
