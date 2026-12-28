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

private theorem win5_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 104572 106105 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win5_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 106105 107639 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win5_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 107639 109173 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win5_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 109173 110707 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win5_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 110707 112241 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win5_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 112241 113775 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win5_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 113775 115309 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win5_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 115309 116843 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win5_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 116843 118377 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win5_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 118377 119911 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win5_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 119911 121445 34232342778768 39 3565334 = true := by
  decide +kernel

private theorem win5_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 121445 122979 34232342778768 39 3565334 = true := by
  decide +kernel

theorem windows5 : Covered plus4 minus4 fees4 1 1 1 0 1 1 104572 122979 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win5_0)
      (Packed.join
      (Fast6.window_sound rates4 win5_1)
      (Fast6.window_sound rates4 win5_2)))
      (Packed.join
      (Fast6.window_sound rates4 win5_3)
      (Packed.join
      (Fast6.window_sound rates4 win5_4)
      (Fast6.window_sound rates4 win5_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win5_6)
      (Packed.join
      (Fast6.window_sound rates4 win5_7)
      (Fast6.window_sound rates4 win5_8)))
      (Packed.join
      (Fast6.window_sound rates4 win5_9)
      (Packed.join
      (Fast6.window_sound rates4 win5_10)
      (Fast6.window_sound rates4 win5_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
