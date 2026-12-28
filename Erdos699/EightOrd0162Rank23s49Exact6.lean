module

public import Erdos699.EightOrd0162Rank23s49Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s49Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win6_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 111908 113389 16731465079171 37 1170589 = true := by
  decide +kernel

private theorem win6_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 113389 114870 16731465079171 37 1170589 = true := by
  decide +kernel

private theorem win6_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 114870 116351 16731465079171 37 1170589 = true := by
  decide +kernel

private theorem win6_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 116351 117832 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win6_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 117832 119313 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win6_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 119313 120795 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win6_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 120795 122276 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win6_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 122276 123757 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win6_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 123757 125238 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win6_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 125238 126719 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win6_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 126719 128200 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win6_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 128200 129682 16731465079171 38 1170589 = true := by
  decide +kernel

theorem windows6 : Covered plus4 minus4 fees4 1 1 1 0 1 1 111908 129682 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s49Floor
