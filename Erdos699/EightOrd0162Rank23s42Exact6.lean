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

private theorem win6_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 122979 124512 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win6_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 124512 126046 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win6_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 126046 127580 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win6_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 127580 129114 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win6_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 129114 130648 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win6_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 130648 132182 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win6_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 132182 133716 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win6_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 133716 135250 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win6_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 135250 136784 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win6_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 136784 138318 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win6_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 138318 139852 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win6_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 139852 141386 34232342778768 39 3565334 = true := by
  decide +kernel

theorem windows6 : Covered plus4 minus4 fees4 1 1 1 0 1 1 122979 141386 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
