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

private theorem win11_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 80181 81523 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win11_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 81523 82865 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win11_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 82865 84207 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win11_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 84207 85549 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win11_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 85549 86891 22078072664613 38 2560000 = true := by
  decide +kernel

theorem windows11 : Covered plus4 minus4 fees4 1 1 1 0 1 1 80181 86891 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win11_0)
      (Fast6.window_sound rates4 win11_1))
      (Packed.join
      (Fast6.window_sound rates4 win11_2)
      (Packed.join
      (Fast6.window_sound rates4 win11_3)
      (Fast6.window_sound rates4 win11_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
