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

private theorem win14_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 100312 101654 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win14_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 101654 102996 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win14_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 102996 104338 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win14_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 104338 105680 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win14_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 105680 107022 22078072664613 38 2560000 = true := by
  decide +kernel

theorem windows14 : Covered plus4 minus4 fees4 1 1 1 0 1 1 100312 107022 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win14_0)
      (Fast6.window_sound rates4 win14_1))
      (Packed.join
      (Fast6.window_sound rates4 win14_2)
      (Packed.join
      (Fast6.window_sound rates4 win14_3)
      (Fast6.window_sound rates4 win14_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
