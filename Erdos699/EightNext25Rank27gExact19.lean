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

private theorem win19_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 133864 135206 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win19_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 135206 136548 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win19_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 136548 137890 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win19_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 137890 139232 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win19_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 139232 140574 22078072664613 39 2560000 = true := by
  decide +kernel

theorem windows19 : Covered plus4 minus4 fees4 1 1 1 0 1 1 133864 140574 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win19_0)
      (Fast6.window_sound rates4 win19_1))
      (Packed.join
      (Fast6.window_sound rates4 win19_2)
      (Packed.join
      (Fast6.window_sound rates4 win19_3)
      (Fast6.window_sound rates4 win19_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
