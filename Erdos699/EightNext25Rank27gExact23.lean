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

private theorem win23_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 160705 162047 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win23_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 162047 163389 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win23_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 163389 164731 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win23_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 164731 166073 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win23_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 166073 167415 22078072664613 39 2560000 = true := by
  decide +kernel

theorem windows23 : Covered plus4 minus4 fees4 1 1 1 0 1 1 160705 167415 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win23_0)
      (Fast6.window_sound rates4 win23_1))
      (Packed.join
      (Fast6.window_sound rates4 win23_2)
      (Packed.join
      (Fast6.window_sound rates4 win23_3)
      (Fast6.window_sound rates4 win23_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
