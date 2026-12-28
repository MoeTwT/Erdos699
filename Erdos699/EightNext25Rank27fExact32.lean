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

private theorem win32_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 224677 226025 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win32_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 226025 227373 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win32_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 227373 228721 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win32_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 228721 230069 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win32_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 230069 231418 29459625035212 40 3600000 = true := by
  decide +kernel

theorem windows32 : Covered plus4 minus4 fees4 1 1 1 0 1 1 224677 231418 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win32_0)
      (Fast6.window_sound rates4 win32_1))
      (Packed.join
      (Fast6.window_sound rates4 win32_2)
      (Packed.join
      (Fast6.window_sound rates4 win32_3)
      (Fast6.window_sound rates4 win32_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
