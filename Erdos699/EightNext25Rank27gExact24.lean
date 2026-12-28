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

private theorem win24_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 167415 168757 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win24_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 168757 170099 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win24_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 170099 171441 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win24_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 171441 172783 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win24_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 172783 174126 22078072664613 39 2560000 = true := by
  decide +kernel

theorem windows24 : Covered plus4 minus4 fees4 1 1 1 0 1 1 167415 174126 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win24_0)
      (Fast6.window_sound rates4 win24_1))
      (Packed.join
      (Fast6.window_sound rates4 win24_2)
      (Packed.join
      (Fast6.window_sound rates4 win24_3)
      (Fast6.window_sound rates4 win24_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
