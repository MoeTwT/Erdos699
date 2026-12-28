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

private theorem win8_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 158734 160312 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win8_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 160312 161890 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win8_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 161890 163468 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win8_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 163468 165046 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win8_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 165046 166624 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win8_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 166624 168202 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win8_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 168202 169780 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win8_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 169780 171358 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win8_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 171358 172936 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win8_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 172936 174514 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win8_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 174514 176092 23592834538918 39 2265000 = true := by
  decide +kernel

private theorem win8_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 176092 177671 23592834538918 39 2265000 = true := by
  decide +kernel

theorem windows8 : Covered plus4 minus4 fees4 1 1 1 0 1 1 158734 177671 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s2Floor
