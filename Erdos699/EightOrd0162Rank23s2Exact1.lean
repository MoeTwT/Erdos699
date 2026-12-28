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

private theorem win1_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 26176 27754 23592834538918 36 2265000 = true := by
  decide +kernel

private theorem win1_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 27754 29332 23592834538918 36 2265000 = true := by
  decide +kernel

private theorem win1_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 29332 30910 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win1_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 30910 32488 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win1_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 32488 34066 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win1_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 34066 35644 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win1_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 35644 37222 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win1_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 37222 38800 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win1_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 38800 40378 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win1_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 40378 41956 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win1_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 41956 43534 23592834538918 37 2265000 = true := by
  decide +kernel

private theorem win1_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 43534 45113 23592834538918 37 2265000 = true := by
  decide +kernel

theorem windows1 : Covered plus4 minus4 fees4 1 1 1 0 1 1 26176 45113 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win1_0)
      (Packed.join
      (Fast6.window_sound rates4 win1_1)
      (Fast6.window_sound rates4 win1_2)))
      (Packed.join
      (Fast6.window_sound rates4 win1_3)
      (Packed.join
      (Fast6.window_sound rates4 win1_4)
      (Fast6.window_sound rates4 win1_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win1_6)
      (Packed.join
      (Fast6.window_sound rates4 win1_7)
      (Fast6.window_sound rates4 win1_8)))
      (Packed.join
      (Fast6.window_sound rates4 win1_9)
      (Packed.join
      (Fast6.window_sound rates4 win1_10)
      (Fast6.window_sound rates4 win1_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s2Floor
