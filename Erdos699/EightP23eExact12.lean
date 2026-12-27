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

private theorem win12_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 84601 85943 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win12_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 85943 87286 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win12_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 87286 88628 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win12_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 88628 89971 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win12_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 89971 91314 14337424851556 37 1159842 = true := by
  decide +kernel

theorem windows12 : Covered plus4 minus4 fees4 1 1 1 0 1 1 84601 91314 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win12_0)
      (Fast6.window_sound rates4 win12_1))
      (Packed.join
      (Fast6.window_sound rates4 win12_2)
      (Packed.join
      (Fast6.window_sound rates4 win12_3)
      (Fast6.window_sound rates4 win12_4))))

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
