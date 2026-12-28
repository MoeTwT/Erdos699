module

public import Erdos699.EightOrd0162Rank25s48Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win10_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 218564 220154 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win10_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 220154 221745 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win10_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 221745 223335 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win10_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 223335 224926 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win10_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 224926 226516 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win10_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 226516 228107 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win10_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 228107 229698 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win10_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 229698 231288 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win10_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 231288 232879 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win10_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 232879 234469 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win10_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 234469 236060 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win10_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 236060 237651 46694655967028 40 3600000 = true := by
  decide +kernel

theorem windows10 : Covered plus4 minus4 fees4 1 1 1 0 1 1 218564 237651 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win10_0)
      (Packed.join
      (Fast6.window_sound rates4 win10_1)
      (Fast6.window_sound rates4 win10_2)))
      (Packed.join
      (Fast6.window_sound rates4 win10_3)
      (Packed.join
      (Fast6.window_sound rates4 win10_4)
      (Fast6.window_sound rates4 win10_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win10_6)
      (Packed.join
      (Fast6.window_sound rates4 win10_7)
      (Fast6.window_sound rates4 win10_8)))
      (Packed.join
      (Fast6.window_sound rates4 win10_9)
      (Packed.join
      (Fast6.window_sound rates4 win10_10)
      (Fast6.window_sound rates4 win10_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
