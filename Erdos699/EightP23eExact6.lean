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

private theorem win6_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 44327 45669 14337424851556 36 1159842 = true := by
  decide +kernel

private theorem win6_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 45669 47011 14337424851556 36 1159842 = true := by
  decide +kernel

private theorem win6_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 47011 48354 14337424851556 36 1159842 = true := by
  decide +kernel

private theorem win6_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 48354 49696 14337424851556 36 1159842 = true := by
  decide +kernel

private theorem win6_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 49696 51039 14337424851556 36 1159842 = true := by
  decide +kernel

theorem windows6 : Covered plus4 minus4 fees4 1 1 1 0 1 1 44327 51039 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win6_0)
      (Fast6.window_sound rates4 win6_1))
      (Packed.join
      (Fast6.window_sound rates4 win6_2)
      (Packed.join
      (Fast6.window_sound rates4 win6_3)
      (Fast6.window_sound rates4 win6_4))))

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
