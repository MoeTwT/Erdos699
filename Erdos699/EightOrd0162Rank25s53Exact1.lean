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

private theorem win1_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 36718 38198 26936655050720 36 1176000 = true := by
  decide +kernel

private theorem win1_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 38198 39679 26936655050720 36 1176000 = true := by
  decide +kernel

private theorem win1_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 39679 41159 26936655050720 36 1176000 = true := by
  decide +kernel

private theorem win1_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 41159 42640 26936655050720 36 1176000 = true := by
  decide +kernel

private theorem win1_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 42640 44120 26936655050720 36 1176000 = true := by
  decide +kernel

private theorem win1_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 44120 45601 26936655050720 36 1176000 = true := by
  decide +kernel

private theorem win1_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 45601 47081 26936655050720 36 1176000 = true := by
  decide +kernel

private theorem win1_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 47081 48562 26936655050720 36 1176000 = true := by
  decide +kernel

private theorem win1_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 48562 50042 26936655050720 36 1176000 = true := by
  decide +kernel

private theorem win1_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 50042 51523 26936655050720 36 1176000 = true := by
  decide +kernel

private theorem win1_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 51523 53003 26936655050720 36 1176000 = true := by
  decide +kernel

private theorem win1_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 53003 54484 26936655050720 36 1176000 = true := by
  decide +kernel

theorem windows1 : Covered plus4 minus4 fees4 1 1 1 0 1 1 36718 54484 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s53Floor
