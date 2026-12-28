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

private theorem win3_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 72249 73729 26936655050720 37 1176000 = true := by
  decide +kernel

private theorem win3_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 73729 75210 26936655050720 37 1176000 = true := by
  decide +kernel

private theorem win3_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 75210 76690 26936655050720 37 1176000 = true := by
  decide +kernel

private theorem win3_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 76690 78171 26936655050720 37 1176000 = true := by
  decide +kernel

private theorem win3_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 78171 79651 26936655050720 37 1176000 = true := by
  decide +kernel

private theorem win3_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 79651 81132 26936655050720 37 1176000 = true := by
  decide +kernel

private theorem win3_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 81132 82612 26936655050720 37 1176000 = true := by
  decide +kernel

private theorem win3_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 82612 84093 26936655050720 37 1176000 = true := by
  decide +kernel

private theorem win3_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 84093 85573 26936655050720 37 1176000 = true := by
  decide +kernel

private theorem win3_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 85573 87054 26936655050720 37 1176000 = true := by
  decide +kernel

private theorem win3_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 87054 88534 26936655050720 37 1176000 = true := by
  decide +kernel

private theorem win3_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 88534 90015 26936655050720 37 1176000 = true := by
  decide +kernel

theorem windows3 : Covered plus4 minus4 fees4 1 1 1 0 1 1 72249 90015 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win3_0)
      (Packed.join
      (Fast6.window_sound rates4 win3_1)
      (Fast6.window_sound rates4 win3_2)))
      (Packed.join
      (Fast6.window_sound rates4 win3_3)
      (Packed.join
      (Fast6.window_sound rates4 win3_4)
      (Fast6.window_sound rates4 win3_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win3_6)
      (Packed.join
      (Fast6.window_sound rates4 win3_7)
      (Fast6.window_sound rates4 win3_8)))
      (Packed.join
      (Fast6.window_sound rates4 win3_9)
      (Packed.join
      (Fast6.window_sound rates4 win3_10)
      (Fast6.window_sound rates4 win3_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s53Floor
