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

private theorem win37_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 254650 255992 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win37_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 255992 257334 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win37_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 257334 258676 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win37_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 258676 260018 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win37_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 260018 261360 22078072664613 40 2560000 = true := by
  decide +kernel

theorem windows37 : Covered plus4 minus4 fees4 1 1 1 0 1 1 254650 261360 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win37_0)
      (Fast6.window_sound rates4 win37_1))
      (Packed.join
      (Fast6.window_sound rates4 win37_2)
      (Packed.join
      (Fast6.window_sound rates4 win37_3)
      (Fast6.window_sound rates4 win37_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
