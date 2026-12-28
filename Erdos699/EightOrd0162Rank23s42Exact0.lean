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

private theorem win0_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 12537 14070 34232342778768 36 3565334 = true := by
  decide +kernel

private theorem win0_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 14070 15604 34232342778768 36 3565334 = true := by
  decide +kernel

private theorem win0_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 15604 17138 34232342778768 36 3565334 = true := by
  decide +kernel

private theorem win0_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 17138 18672 34232342778768 36 3565334 = true := by
  decide +kernel

private theorem win0_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 18672 20206 34232342778768 37 3565334 = true := by
  decide +kernel

private theorem win0_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 20206 21740 34232342778768 37 3565334 = true := by
  decide +kernel

private theorem win0_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 21740 23274 34232342778768 37 3565334 = true := by
  decide +kernel

private theorem win0_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 23274 24808 34232342778768 37 3565334 = true := by
  decide +kernel

private theorem win0_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 24808 26342 34232342778768 37 3565334 = true := by
  decide +kernel

private theorem win0_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 26342 27876 34232342778768 37 3565334 = true := by
  decide +kernel

private theorem win0_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 27876 29410 34232342778768 37 3565334 = true := by
  decide +kernel

private theorem win0_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 29410 30944 34232342778768 37 3565334 = true := by
  decide +kernel

theorem windows0 : Covered plus4 minus4 fees4 1 1 1 0 1 1 12537 30944 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_0)
      (Packed.join
      (Fast6.window_sound rates4 win0_1)
      (Fast6.window_sound rates4 win0_2)))
      (Packed.join
      (Fast6.window_sound rates4 win0_3)
      (Packed.join
      (Fast6.window_sound rates4 win0_4)
      (Fast6.window_sound rates4 win0_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_6)
      (Packed.join
      (Fast6.window_sound rates4 win0_7)
      (Fast6.window_sound rates4 win0_8)))
      (Packed.join
      (Fast6.window_sound rates4 win0_9)
      (Packed.join
      (Fast6.window_sound rates4 win0_10)
      (Fast6.window_sound rates4 win0_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
