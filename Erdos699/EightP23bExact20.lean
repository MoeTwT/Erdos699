module

public import Erdos699.EightP23bWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win20_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 146936 148268 29558127334125 38 1176000 = true := by
  decide +kernel

private theorem win20_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 148268 149601 29558127334125 38 1176000 = true := by
  decide +kernel

private theorem win20_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 149601 150934 29558127334125 38 1176000 = true := by
  decide +kernel

private theorem win20_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 150934 152267 29558127334125 38 1176000 = true := by
  decide +kernel

private theorem win20_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 152267 153600 29558127334125 38 1176000 = true := by
  decide +kernel

theorem windows20 : Covered plus4 minus4 fees4 1 1 1 0 1 1 146936 153600 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win20_0)
      (Fast6.window_sound rates4 win20_1))
      (Packed.join
      (Fast6.window_sound rates4 win20_2)
      (Packed.join
      (Fast6.window_sound rates4 win20_3)
      (Fast6.window_sound rates4 win20_4))))

end Erdos699.Peaks.Eight.FourPoint.P23bFloor
