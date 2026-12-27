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

private theorem win14_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 98026 99368 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win14_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 99368 100710 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win14_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 100710 102053 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win14_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 102053 103395 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win14_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 103395 104738 14337424851556 37 1159842 = true := by
  decide +kernel

theorem windows14 : Covered plus4 minus4 fees4 1 1 1 0 1 1 98026 104738 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win14_0)
      (Fast6.window_sound rates4 win14_1))
      (Packed.join
      (Fast6.window_sound rates4 win14_2)
      (Packed.join
      (Fast6.window_sound rates4 win14_3)
      (Fast6.window_sound rates4 win14_4))))

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
