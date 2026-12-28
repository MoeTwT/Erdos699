module

public import Erdos699.EightOrd0162Rank23s42Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win7_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 141386 142919 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win7_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 142919 144453 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win7_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 144453 145987 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win7_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 145987 147521 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win7_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 147521 149055 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win7_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 149055 150589 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win7_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 150589 152123 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win7_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 152123 153657 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win7_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 153657 155191 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win7_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 155191 156725 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win7_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 156725 158259 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win7_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 158259 159793 34232342778768 40 3565334 = true := by
  decide +kernel

theorem windows7 : Covered plus4 minus4 fees4 1 1 1 0 1 1 141386 159793 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win7_0)
      (Packed.join
      (Fast6.window_sound rates4 win7_1)
      (Fast6.window_sound rates4 win7_2)))
      (Packed.join
      (Fast6.window_sound rates4 win7_3)
      (Packed.join
      (Fast6.window_sound rates4 win7_4)
      (Fast6.window_sound rates4 win7_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win7_6)
      (Packed.join
      (Fast6.window_sound rates4 win7_7)
      (Fast6.window_sound rates4 win7_8)))
      (Packed.join
      (Fast6.window_sound rates4 win7_9)
      (Packed.join
      (Fast6.window_sound rates4 win7_10)
      (Fast6.window_sound rates4 win7_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
