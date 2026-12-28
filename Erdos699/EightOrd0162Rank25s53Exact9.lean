module

public import Erdos699.EightOrd0162Rank25s53Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s53Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win9_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 178842 180322 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win9_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 180322 181803 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win9_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 181803 183283 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win9_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 183283 184764 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win9_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 184764 186244 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win9_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 186244 187725 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win9_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 187725 189205 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win9_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 189205 190686 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win9_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 190686 192166 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win9_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 192166 193647 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win9_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 193647 195127 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win9_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 195127 196608 26936655050720 38 1176000 = true := by
  decide +kernel

theorem windows9 : Covered plus4 minus4 fees4 1 1 1 0 1 1 178842 196608 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win9_0)
      (Packed.join
      (Fast6.window_sound rates4 win9_1)
      (Fast6.window_sound rates4 win9_2)))
      (Packed.join
      (Fast6.window_sound rates4 win9_3)
      (Packed.join
      (Fast6.window_sound rates4 win9_4)
      (Fast6.window_sound rates4 win9_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win9_6)
      (Packed.join
      (Fast6.window_sound rates4 win9_7)
      (Fast6.window_sound rates4 win9_8)))
      (Packed.join
      (Fast6.window_sound rates4 win9_9)
      (Packed.join
      (Fast6.window_sound rates4 win9_10)
      (Fast6.window_sound rates4 win9_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s53Floor
