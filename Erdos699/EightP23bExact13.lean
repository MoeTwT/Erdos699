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

private theorem win13_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 100290 101622 29558127334125 37 1176000 = true := by
  decide +kernel

private theorem win13_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 101622 102955 29558127334125 37 1176000 = true := by
  decide +kernel

private theorem win13_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 102955 104288 29558127334125 37 1176000 = true := by
  decide +kernel

private theorem win13_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 104288 105621 29558127334125 37 1176000 = true := by
  decide +kernel

private theorem win13_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 105621 106954 29558127334125 37 1176000 = true := by
  decide +kernel

theorem windows13 : Covered plus4 minus4 fees4 1 1 1 0 1 1 100290 106954 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win13_0)
      (Fast6.window_sound rates4 win13_1))
      (Packed.join
      (Fast6.window_sound rates4 win13_2)
      (Packed.join
      (Fast6.window_sound rates4 win13_3)
      (Fast6.window_sound rates4 win13_4))))

end Erdos699.Peaks.Eight.FourPoint.P23bFloor
