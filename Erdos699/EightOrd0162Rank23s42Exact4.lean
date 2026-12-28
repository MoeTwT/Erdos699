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

private theorem win4_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 86165 87698 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win4_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 87698 89232 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win4_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 89232 90766 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win4_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 90766 92300 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win4_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 92300 93834 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win4_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 93834 95368 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win4_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 95368 96902 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win4_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 96902 98436 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win4_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 98436 99970 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win4_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 99970 101504 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win4_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 101504 103038 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win4_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 103038 104572 34232342778768 39 3565334 = true := by
  decide +kernel

theorem windows4 : Covered plus4 minus4 fees4 1 1 1 0 1 1 86165 104572 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win4_0)
      (Packed.join
      (Fast6.window_sound rates4 win4_1)
      (Fast6.window_sound rates4 win4_2)))
      (Packed.join
      (Fast6.window_sound rates4 win4_3)
      (Packed.join
      (Fast6.window_sound rates4 win4_4)
      (Fast6.window_sound rates4 win4_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win4_6)
      (Packed.join
      (Fast6.window_sound rates4 win4_7)
      (Fast6.window_sound rates4 win4_8)))
      (Packed.join
      (Fast6.window_sound rates4 win4_9)
      (Packed.join
      (Fast6.window_sound rates4 win4_10)
      (Fast6.window_sound rates4 win4_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
