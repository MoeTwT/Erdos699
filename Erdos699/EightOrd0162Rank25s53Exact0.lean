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

private theorem win0_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 18953 20433 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem win0_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 20433 21913 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem win0_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 21913 23394 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem win0_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 23394 24874 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem win0_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 24874 26355 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem win0_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 26355 27835 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem win0_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 27835 29315 26936655050720 36 1176000 = true := by
  decide +kernel

private theorem win0_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 29315 30796 26936655050720 36 1176000 = true := by
  decide +kernel

private theorem win0_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 30796 32276 26936655050720 36 1176000 = true := by
  decide +kernel

private theorem win0_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 32276 33757 26936655050720 36 1176000 = true := by
  decide +kernel

private theorem win0_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 33757 35237 26936655050720 36 1176000 = true := by
  decide +kernel

private theorem win0_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 35237 36718 26936655050720 36 1176000 = true := by
  decide +kernel

theorem windows0 : Covered plus4 minus4 fees4 1 1 1 0 1 1 18953 36718 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_0)
      (Packed.join
      (Fast6.window_sound rates4 win0_1)
      (Fast6.window_sound rates4 win0_2)))
      (Packed.join
      (Fast6.window_sound rates4 win0_3)
      (Packed.join
      (Fast6.window_sound rates4 win0_4)
      (Fast6.window_sound rates4 win0_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_6)
      (Packed.join
      (Fast6.window_sound rates4 win0_7)
      (Fast6.window_sound rates4 win0_8)))
      (Packed.join
      (Fast6.window_sound rates4 win0_9)
      (Packed.join
      (Fast6.window_sound rates4 win0_10)
      (Fast6.window_sound rates4 win0_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s53Floor
