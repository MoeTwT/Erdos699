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

private theorem win7_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 129682 131163 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win7_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 131163 132644 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win7_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 132644 134125 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win7_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 134125 135606 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win7_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 135606 137087 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win7_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 137087 138569 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win7_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 138569 140050 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win7_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 140050 141531 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win7_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 141531 143012 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win7_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 143012 144493 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win7_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 144493 145974 16731465079171 38 1170589 = true := by
  decide +kernel

private theorem win7_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 145974 147456 16731465079171 38 1170589 = true := by
  decide +kernel

theorem windows7 : Covered plus4 minus4 fees4 1 1 1 0 1 1 129682 147456 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s49Floor
