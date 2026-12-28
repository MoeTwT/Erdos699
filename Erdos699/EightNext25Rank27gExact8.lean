module

public import Erdos699.EightNext25Rank27gWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win8_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 60050 61392 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win8_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 61392 62734 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win8_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 62734 64076 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win8_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 64076 65418 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win8_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 65418 66760 22078072664613 38 2560000 = true := by
  decide +kernel

theorem windows8 : Covered plus4 minus4 fees4 1 1 1 0 1 1 60050 66760 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win8_0)
      (Fast6.window_sound rates4 win8_1))
      (Packed.join
      (Fast6.window_sound rates4 win8_2)
      (Packed.join
      (Fast6.window_sound rates4 win8_3)
      (Fast6.window_sound rates4 win8_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
