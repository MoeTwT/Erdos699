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

private theorem win36_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 247939 249281 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win36_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 249281 250623 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win36_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 250623 251965 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win36_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 251965 253307 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win36_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 253307 254650 22078072664613 40 2560000 = true := by
  decide +kernel

theorem windows36 : Covered plus4 minus4 fees4 1 1 1 0 1 1 247939 254650 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win36_0)
      (Fast6.window_sound rates4 win36_1))
      (Packed.join
      (Fast6.window_sound rates4 win36_2)
      (Packed.join
      (Fast6.window_sound rates4 win36_3)
      (Fast6.window_sound rates4 win36_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
