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

private theorem win4_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 104043 105633 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win4_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 105633 107224 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win4_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 107224 108814 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win4_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 108814 110405 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win4_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 110405 111995 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win4_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 111995 113586 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win4_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 113586 115177 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win4_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 115177 116767 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win4_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 116767 118358 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win4_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 118358 119948 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win4_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 119948 121539 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win4_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 121539 123130 46694655967028 39 3600000 = true := by
  decide +kernel

theorem windows4 : Covered plus4 minus4 fees4 1 1 1 0 1 1 104043 123130 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win4_0)
      (Packed.join
      (Fast6.window_sound rates4 win4_1)
      (Fast6.window_sound rates4 win4_2)))
      (Packed.join
      (Fast6.window_sound rates4 win4_3)
      (Packed.join
      (Fast6.window_sound rates4 win4_4)
      (Fast6.window_sound rates4 win4_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win4_6)
      (Packed.join
      (Fast6.window_sound rates4 win4_7)
      (Fast6.window_sound rates4 win4_8)))
      (Packed.join
      (Fast6.window_sound rates4 win4_9)
      (Packed.join
      (Fast6.window_sound rates4 win4_10)
      (Fast6.window_sound rates4 win4_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
