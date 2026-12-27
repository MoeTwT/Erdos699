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

private theorem win20_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 138300 139642 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win20_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 139642 140985 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win20_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 140985 142327 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win20_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 142327 143670 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win20_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 143670 145013 14337424851556 38 1159842 = true := by
  decide +kernel

theorem windows20 : Covered plus4 minus4 fees4 1 1 1 0 1 1 138300 145013 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win20_0)
      (Fast6.window_sound rates4 win20_1))
      (Packed.join
      (Fast6.window_sound rates4 win20_2)
      (Packed.join
      (Fast6.window_sound rates4 win20_3)
      (Fast6.window_sound rates4 win20_4))))

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
