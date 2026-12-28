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

private theorem win8_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 161077 162557 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win8_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 162557 164037 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win8_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 164037 165518 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win8_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 165518 166998 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win8_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 166998 168479 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win8_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 168479 169959 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win8_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 169959 171439 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win8_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 171439 172920 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win8_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 172920 174400 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win8_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 174400 175881 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win8_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 175881 177361 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win8_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 177361 178842 26936655050720 38 1176000 = true := by
  decide +kernel

theorem windows8 : Covered plus4 minus4 fees4 1 1 1 0 1 1 161077 178842 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s53Floor
