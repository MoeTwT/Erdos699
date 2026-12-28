module

public import Erdos699.EightNext25Rank23gWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win45_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 312552 313896 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win45_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 313896 315240 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win45_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 315240 316585 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win45_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 316585 317929 32438249546901 41 3600000 = true := by
  decide +kernel

private theorem win45_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 317929 319274 32438249546901 41 3600000 = true := by
  decide +kernel

theorem windows45 : Covered plus4 minus4 fees4 1 1 1 0 1 1 312552 319274 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win45_0)
      (Fast6.window_sound rates4 win45_1))
      (Packed.join
      (Fast6.window_sound rates4 win45_2)
      (Packed.join
      (Fast6.window_sound rates4 win45_3)
      (Fast6.window_sound rates4 win45_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
