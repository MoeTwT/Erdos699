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

private theorem win8_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 180390 181980 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win8_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 181980 183571 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win8_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 183571 185161 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win8_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 185161 186752 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win8_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 186752 188342 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win8_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 188342 189933 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win8_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 189933 191524 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win8_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 191524 193114 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win8_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 193114 194705 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win8_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 194705 196295 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win8_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 196295 197886 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win8_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 197886 199477 46694655967028 40 3600000 = true := by
  decide +kernel

theorem windows8 : Covered plus4 minus4 fees4 1 1 1 0 1 1 180390 199477 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
