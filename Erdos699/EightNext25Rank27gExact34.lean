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

private theorem win34_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 234519 235861 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win34_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 235861 237203 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win34_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 237203 238545 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win34_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 238545 239887 22078072664613 40 2560000 = true := by
  decide +kernel

private theorem win34_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 239887 241229 22078072664613 40 2560000 = true := by
  decide +kernel

theorem windows34 : Covered plus4 minus4 fees4 1 1 1 0 1 1 234519 241229 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win34_0)
      (Fast6.window_sound rates4 win34_1))
      (Packed.join
      (Fast6.window_sound rates4 win34_2)
      (Packed.join
      (Fast6.window_sound rates4 win34_3)
      (Fast6.window_sound rates4 win34_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
