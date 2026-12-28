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

private theorem win12_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 86891 88233 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win12_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 88233 89575 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win12_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 89575 90917 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win12_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 90917 92259 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win12_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 92259 93602 22078072664613 38 2560000 = true := by
  decide +kernel

theorem windows12 : Covered plus4 minus4 fees4 1 1 1 0 1 1 86891 93602 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win12_0)
      (Fast6.window_sound rates4 win12_1))
      (Packed.join
      (Fast6.window_sound rates4 win12_2)
      (Packed.join
      (Fast6.window_sound rates4 win12_3)
      (Fast6.window_sound rates4 win12_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
