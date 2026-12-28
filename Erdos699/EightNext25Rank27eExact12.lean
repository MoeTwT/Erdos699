module

public import Erdos699.EightNext25Rank27eWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win12_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 83436 84767 14947012733976 37 1176000 = true := by
  decide +kernel

private theorem win12_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 84767 86098 14947012733976 37 1176000 = true := by
  decide +kernel

private theorem win12_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 86098 87430 14947012733976 37 1176000 = true := by
  decide +kernel

private theorem win12_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 87430 88761 14947012733976 37 1176000 = true := by
  decide +kernel

private theorem win12_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 88761 90093 14947012733976 37 1176000 = true := by
  decide +kernel

theorem windows12 : Covered plus4 minus4 fees4 1 1 1 0 1 1 83436 90093 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win12_0)
      (Fast6.window_sound rates4 win12_1))
      (Packed.join
      (Fast6.window_sound rates4 win12_2)
      (Packed.join
      (Fast6.window_sound rates4 win12_3)
      (Fast6.window_sound rates4 win12_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
