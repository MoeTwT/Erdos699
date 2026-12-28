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

private theorem win12_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 256738 258328 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win12_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 258328 259919 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win12_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 259919 261509 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win12_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 261509 263100 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win12_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 263100 264690 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win12_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 264690 266281 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win12_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 266281 267872 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win12_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 267872 269462 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win12_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 269462 271053 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win12_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 271053 272643 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win12_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 272643 274234 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win12_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 274234 275825 46694655967028 40 3600000 = true := by
  decide +kernel

theorem windows12 : Covered plus4 minus4 fees4 1 1 1 0 1 1 256738 275825 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win12_0)
      (Packed.join
      (Fast6.window_sound rates4 win12_1)
      (Fast6.window_sound rates4 win12_2)))
      (Packed.join
      (Fast6.window_sound rates4 win12_3)
      (Packed.join
      (Fast6.window_sound rates4 win12_4)
      (Fast6.window_sound rates4 win12_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win12_6)
      (Packed.join
      (Fast6.window_sound rates4 win12_7)
      (Fast6.window_sound rates4 win12_8)))
      (Packed.join
      (Fast6.window_sound rates4 win12_9)
      (Packed.join
      (Fast6.window_sound rates4 win12_10)
      (Fast6.window_sound rates4 win12_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
