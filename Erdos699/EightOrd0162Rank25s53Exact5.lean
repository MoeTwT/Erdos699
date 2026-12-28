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

private theorem win5_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 107780 109260 26936655050720 37 1176000 = true := by
  decide +kernel

private theorem win5_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 109260 110741 26936655050720 37 1176000 = true := by
  decide +kernel

private theorem win5_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 110741 112221 26936655050720 37 1176000 = true := by
  decide +kernel

private theorem win5_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 112221 113702 26936655050720 37 1176000 = true := by
  decide +kernel

private theorem win5_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 113702 115182 26936655050720 37 1176000 = true := by
  decide +kernel

private theorem win5_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 115182 116663 26936655050720 37 1176000 = true := by
  decide +kernel

private theorem win5_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 116663 118143 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win5_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 118143 119624 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win5_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 119624 121104 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win5_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 121104 122585 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win5_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 122585 124065 26936655050720 38 1176000 = true := by
  decide +kernel

private theorem win5_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 124065 125546 26936655050720 38 1176000 = true := by
  decide +kernel

theorem windows5 : Covered plus4 minus4 fees4 1 1 1 0 1 1 107780 125546 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s53Floor
