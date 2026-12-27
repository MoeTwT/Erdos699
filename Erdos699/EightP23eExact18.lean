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

private theorem win18_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 124876 126218 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win18_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 126218 127560 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win18_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 127560 128903 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win18_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 128903 130245 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win18_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 130245 131588 14337424851556 38 1159842 = true := by
  decide +kernel

theorem windows18 : Covered plus4 minus4 fees4 1 1 1 0 1 1 124876 131588 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win18_0)
      (Fast6.window_sound rates4 win18_1))
      (Packed.join
      (Fast6.window_sound rates4 win18_2)
      (Packed.join
      (Fast6.window_sound rates4 win18_3)
      (Fast6.window_sound rates4 win18_4))))

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
