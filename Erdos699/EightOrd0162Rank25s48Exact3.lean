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

private theorem win3_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 84956 86546 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win3_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 86546 88137 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win3_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 88137 89727 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win3_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 89727 91318 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win3_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 91318 92908 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win3_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 92908 94499 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win3_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 94499 96090 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win3_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 96090 97680 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win3_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 97680 99271 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win3_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 99271 100861 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win3_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 100861 102452 46694655967028 39 3600000 = true := by
  decide +kernel

private theorem win3_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 102452 104043 46694655967028 39 3600000 = true := by
  decide +kernel

theorem windows3 : Covered plus4 minus4 fees4 1 1 1 0 1 1 84956 104043 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
