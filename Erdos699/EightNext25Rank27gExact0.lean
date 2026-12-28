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

private theorem win0_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 6368 7710 22078072664613 35 2560000 = true := by
  decide +kernel

private theorem win0_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 7710 9052 22078072664613 35 2560000 = true := by
  decide +kernel

private theorem win0_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 9052 10394 22078072664613 35 2560000 = true := by
  decide +kernel

private theorem win0_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 10394 11736 22078072664613 35 2560000 = true := by
  decide +kernel

private theorem win0_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 11736 13078 22078072664613 35 2560000 = true := by
  decide +kernel

theorem windows0 : Covered plus4 minus4 fees4 1 1 1 0 1 1 6368 13078 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_0)
      (Fast6.window_sound rates4 win0_1))
      (Packed.join
      (Fast6.window_sound rates4 win0_2)
      (Packed.join
      (Fast6.window_sound rates4 win0_3)
      (Fast6.window_sound rates4 win0_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
