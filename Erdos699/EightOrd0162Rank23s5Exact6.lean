module

public import Erdos699.EightOrd0162Rank23s5Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win6_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 123326 124874 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win6_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 124874 126422 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win6_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 126422 127970 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win6_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 127970 129518 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win6_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 129518 131066 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win6_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 131066 132615 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win6_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 132615 134163 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win6_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 134163 135711 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win6_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 135711 137259 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win6_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 137259 138807 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win6_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 138807 140355 36019565295464 39 3600000 = true := by
  decide +kernel

private theorem win6_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 140355 141904 36019565295464 39 3600000 = true := by
  decide +kernel

theorem windows6 : Covered plus4 minus4 fees4 1 1 1 0 1 1 123326 141904 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win6_0)
      (Packed.join
      (Fast6.window_sound rates4 win6_1)
      (Fast6.window_sound rates4 win6_2)))
      (Packed.join
      (Fast6.window_sound rates4 win6_3)
      (Packed.join
      (Fast6.window_sound rates4 win6_4)
      (Fast6.window_sound rates4 win6_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win6_6)
      (Packed.join
      (Fast6.window_sound rates4 win6_7)
      (Fast6.window_sound rates4 win6_8)))
      (Packed.join
      (Fast6.window_sound rates4 win6_9)
      (Packed.join
      (Fast6.window_sound rates4 win6_10)
      (Fast6.window_sound rates4 win6_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
