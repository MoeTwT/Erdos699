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

private theorem win13_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 275825 277415 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win13_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 277415 279006 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win13_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 279006 280596 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win13_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 280596 282187 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win13_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 282187 283777 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win13_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 283777 285368 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win13_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 285368 286959 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win13_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 286959 288549 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win13_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 288549 290140 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win13_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 290140 291730 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win13_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 291730 293321 46694655967028 40 3600000 = true := by
  decide +kernel

private theorem win13_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 293321 294912 46694655967028 40 3600000 = true := by
  decide +kernel

theorem windows13 : Covered plus4 minus4 fees4 1 1 1 0 1 1 275825 294912 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win13_0)
      (Packed.join
      (Fast6.window_sound rates4 win13_1)
      (Fast6.window_sound rates4 win13_2)))
      (Packed.join
      (Fast6.window_sound rates4 win13_3)
      (Packed.join
      (Fast6.window_sound rates4 win13_4)
      (Fast6.window_sound rates4 win13_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win13_6)
      (Packed.join
      (Fast6.window_sound rates4 win13_7)
      (Fast6.window_sound rates4 win13_8)))
      (Packed.join
      (Fast6.window_sound rates4 win13_9)
      (Packed.join
      (Fast6.window_sound rates4 win13_10)
      (Fast6.window_sound rates4 win13_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
