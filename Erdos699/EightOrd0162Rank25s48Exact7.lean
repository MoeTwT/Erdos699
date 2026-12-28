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

private theorem win7_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 161304 162894 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win7_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 162894 164485 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win7_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 164485 166075 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win7_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 166075 167666 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win7_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 167666 169256 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win7_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 169256 170847 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win7_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 170847 172437 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win7_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 172437 174028 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win7_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 174028 175618 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win7_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 175618 177209 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win7_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 177209 178799 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win7_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 178799 180390 46694655967028 40 3600000 = true := by
  decide +kernel

theorem windows7 : Covered plus4 minus4 fees4 1 1 1 0 1 1 161304 180390 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win7_0)
      (Packed.join
      (Fast6.window_sound rates4 win7_1)
      (Fast6.window_sound rates4 win7_2)))
      (Packed.join
      (Fast6.window_sound rates4 win7_3)
      (Packed.join
      (Fast6.window_sound rates4 win7_4)
      (Fast6.window_sound rates4 win7_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win7_6)
      (Packed.join
      (Fast6.window_sound rates4 win7_7)
      (Fast6.window_sound rates4 win7_8)))
      (Packed.join
      (Fast6.window_sound rates4 win7_9)
      (Packed.join
      (Fast6.window_sound rates4 win7_10)
      (Fast6.window_sound rates4 win7_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
