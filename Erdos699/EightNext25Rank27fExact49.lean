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

private theorem win49_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 339283 340631 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win49_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 340631 341979 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win49_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 341979 343328 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win49_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 343328 344676 29459625035212 41 3600000 = true := by
  decide +kernel

private theorem win49_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 344676 346025 29459625035212 41 3600000 = true := by
  decide +kernel

theorem windows49 : Covered plus4 minus4 fees4 1 1 1 0 1 1 339283 346025 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win49_0)
      (Fast6.window_sound rates4 win49_1))
      (Packed.join
      (Fast6.window_sound rates4 win49_2)
      (Packed.join
      (Fast6.window_sound rates4 win49_3)
      (Fast6.window_sound rates4 win49_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
