module

public import Erdos699.EightP23eWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23eFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win23_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 158438 159780 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win23_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 159780 161122 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win23_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 161122 162465 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win23_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 162465 163807 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win23_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 163807 165150 14337424851556 38 1159842 = true := by
  decide +kernel

theorem windows23 : Covered plus4 minus4 fees4 1 1 1 0 1 1 158438 165150 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win23_0)
      (Fast6.window_sound rates4 win23_1))
      (Packed.join
      (Fast6.window_sound rates4 win23_2)
      (Packed.join
      (Fast6.window_sound rates4 win23_3)
      (Fast6.window_sound rates4 win23_4))))

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
