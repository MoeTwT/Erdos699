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

private theorem win7_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 53340 54682 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win7_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 54682 56024 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win7_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 56024 57366 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win7_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 57366 58708 22078072664613 38 2560000 = true := by
  decide +kernel

private theorem win7_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 58708 60050 22078072664613 38 2560000 = true := by
  decide +kernel

theorem windows7 : Covered plus4 minus4 fees4 1 1 1 0 1 1 53340 60050 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win7_0)
      (Fast6.window_sound rates4 win7_1))
      (Packed.join
      (Fast6.window_sound rates4 win7_2)
      (Packed.join
      (Fast6.window_sound rates4 win7_3)
      (Fast6.window_sound rates4 win7_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
