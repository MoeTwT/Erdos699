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

private theorem win4_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 82987 84565 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win4_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 84565 86143 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win4_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 86143 87721 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win4_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 87721 89299 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win4_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 89299 90877 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win4_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 90877 92455 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win4_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 92455 94033 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win4_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 94033 95611 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win4_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 95611 97189 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win4_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 97189 98767 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win4_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 98767 100345 23592834538918 38 2265000 = true := by
  decide +kernel

private theorem win4_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 100345 101924 23592834538918 38 2265000 = true := by
  decide +kernel

theorem windows4 : Covered plus4 minus4 fees4 1 1 1 0 1 1 82987 101924 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s2Floor
