module

public import Erdos699.EightOrd0162Rank23s46Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s46Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win5_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 93687 95180 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win5_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 95180 96674 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win5_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 96674 98167 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win5_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 98167 99661 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win5_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 99661 101154 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win5_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 101154 102648 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win5_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 102648 104142 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win5_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 104142 105635 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win5_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 105635 107129 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win5_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 107129 108622 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win5_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 108622 110116 13196287859280 37 1176000 = true := by
  decide +kernel

private theorem win5_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 110116 111610 13196287859280 37 1176000 = true := by
  decide +kernel

theorem windows5 : Covered plus4 minus4 fees4 1 1 1 0 1 1 93687 111610 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s46Floor
