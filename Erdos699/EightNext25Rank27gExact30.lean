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

private theorem win30_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 207677 209019 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win30_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 209019 210361 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win30_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 210361 211703 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win30_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 211703 213045 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win30_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 213045 214388 22078072664613 39 2560000 = true := by
  decide +kernel

theorem windows30 : Covered plus4 minus4 fees4 1 1 1 0 1 1 207677 214388 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win30_0)
      (Fast6.window_sound rates4 win30_1))
      (Packed.join
      (Fast6.window_sound rates4 win30_2)
      (Packed.join
      (Fast6.window_sound rates4 win30_3)
      (Fast6.window_sound rates4 win30_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
