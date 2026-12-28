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

private theorem win11_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 237651 239241 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win11_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 239241 240832 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win11_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 240832 242422 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win11_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 242422 244013 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win11_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 244013 245603 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win11_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 245603 247194 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win11_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 247194 248785 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win11_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 248785 250375 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win11_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 250375 251966 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win11_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 251966 253556 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win11_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 253556 255147 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win11_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 255147 256738 46694655967028 40 3600000 = true := by
  decide +kernel

theorem windows11 : Covered plus4 minus4 fees4 1 1 1 0 1 1 237651 256738 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win11_0)
      (Packed.join
      (Fast6.window_sound rates4 win11_1)
      (Fast6.window_sound rates4 win11_2)))
      (Packed.join
      (Fast6.window_sound rates4 win11_3)
      (Packed.join
      (Fast6.window_sound rates4 win11_4)
      (Fast6.window_sound rates4 win11_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win11_6)
      (Packed.join
      (Fast6.window_sound rates4 win11_7)
      (Fast6.window_sound rates4 win11_8)))
      (Packed.join
      (Fast6.window_sound rates4 win11_9)
      (Packed.join
      (Fast6.window_sound rates4 win11_10)
      (Fast6.window_sound rates4 win11_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
