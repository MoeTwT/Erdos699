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

private theorem win9_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 178200 179734 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win9_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 179734 181268 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win9_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 181268 182802 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win9_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 182802 184336 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win9_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 184336 185870 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win9_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 185870 187404 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win9_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 187404 188938 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win9_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 188938 190472 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win9_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 190472 192006 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win9_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 192006 193540 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win9_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 193540 195074 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win9_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 195074 196608 34232342778768 40 3565334 = true := by
  decide +kernel

theorem windows9 : Covered plus4 minus4 fees4 1 1 1 0 1 1 178200 196608 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win9_0)
      (Packed.join
      (Fast6.window_sound rates4 win9_1)
      (Fast6.window_sound rates4 win9_2)))
      (Packed.join
      (Fast6.window_sound rates4 win9_3)
      (Packed.join
      (Fast6.window_sound rates4 win9_4)
      (Fast6.window_sound rates4 win9_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win9_6)
      (Packed.join
      (Fast6.window_sound rates4 win9_7)
      (Fast6.window_sound rates4 win9_8)))
      (Packed.join
      (Fast6.window_sound rates4 win9_9)
      (Packed.join
      (Fast6.window_sound rates4 win9_10)
      (Fast6.window_sound rates4 win9_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
