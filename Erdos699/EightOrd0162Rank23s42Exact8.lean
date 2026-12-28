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

private theorem win8_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 159793 161326 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win8_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 161326 162860 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win8_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 162860 164394 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win8_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 164394 165928 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win8_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 165928 167462 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win8_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 167462 168996 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win8_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 168996 170530 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win8_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 170530 172064 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win8_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 172064 173598 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win8_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 173598 175132 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win8_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 175132 176666 34232342778768 40 3565334 = true := by
  decide +kernel

private theorem win8_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 176666 178200 34232342778768 40 3565334 = true := by
  decide +kernel

theorem windows8 : Covered plus4 minus4 fees4 1 1 1 0 1 1 159793 178200 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win8_0)
      (Packed.join
      (Fast6.window_sound rates4 win8_1)
      (Fast6.window_sound rates4 win8_2)))
      (Packed.join
      (Fast6.window_sound rates4 win8_3)
      (Packed.join
      (Fast6.window_sound rates4 win8_4)
      (Fast6.window_sound rates4 win8_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win8_6)
      (Packed.join
      (Fast6.window_sound rates4 win8_7)
      (Fast6.window_sound rates4 win8_8)))
      (Packed.join
      (Fast6.window_sound rates4 win8_9)
      (Packed.join
      (Fast6.window_sound rates4 win8_10)
      (Fast6.window_sound rates4 win8_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
