module

public import Erdos699.EightNext25Rank27fWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win43_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 298834 300182 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win43_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 300182 301530 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win43_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 301530 302878 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win43_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 302878 304226 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win43_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 304226 305575 29459625035212 41 3600000 = true := by
  decide +kernel

theorem windows43 : Covered plus4 minus4 fees4 1 1 1 0 1 1 298834 305575 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win43_0)
      (Fast6.window_sound rates4 win43_1))
      (Packed.join
      (Fast6.window_sound rates4 win43_2)
      (Packed.join
      (Fast6.window_sound rates4 win43_3)
      (Fast6.window_sound rates4 win43_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
