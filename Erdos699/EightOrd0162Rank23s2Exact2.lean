module

public import Erdos699.EightOrd0162Rank23s2Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s2Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win2_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 45113 46691 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win2_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 46691 48269 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win2_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 48269 49847 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win2_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 49847 51425 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win2_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 51425 53003 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win2_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 53003 54581 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win2_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 54581 56159 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win2_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 56159 57737 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win2_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 57737 59315 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win2_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 59315 60893 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win2_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 60893 62471 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win2_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 62471 64050 23592834538918 38 2265000 = true := by
  decide +kernel

theorem windows2 : Covered plus4 minus4 fees4 1 1 1 0 1 1 45113 64050 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win2_0)
      (Packed.join
      (Fast6.window_sound rates4 win2_1)
      (Fast6.window_sound rates4 win2_2)))
      (Packed.join
      (Fast6.window_sound rates4 win2_3)
      (Packed.join
      (Fast6.window_sound rates4 win2_4)
      (Fast6.window_sound rates4 win2_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win2_6)
      (Packed.join
      (Fast6.window_sound rates4 win2_7)
      (Fast6.window_sound rates4 win2_8)))
      (Packed.join
      (Fast6.window_sound rates4 win2_9)
      (Packed.join
      (Fast6.window_sound rates4 win2_10)
      (Fast6.window_sound rates4 win2_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s2Floor
