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

private theorem win27_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 187546 188888 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win27_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 188888 190230 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win27_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 190230 191572 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win27_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 191572 192914 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win27_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 192914 194257 22078072664613 39 2560000 = true := by
  decide +kernel

theorem windows27 : Covered plus4 minus4 fees4 1 1 1 0 1 1 187546 194257 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win27_0)
      (Fast6.window_sound rates4 win27_1))
      (Packed.join
      (Fast6.window_sound rates4 win27_2)
      (Packed.join
      (Fast6.window_sound rates4 win27_3)
      (Fast6.window_sound rates4 win27_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
