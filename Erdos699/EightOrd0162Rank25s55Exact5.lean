module

public import Erdos699.EightOrd0162Rank25s55Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win5_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 105519 107097 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win5_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 107097 108675 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win5_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 108675 110253 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win5_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 110253 111832 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win5_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 111832 113410 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win5_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 113410 114988 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win5_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 114988 116566 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win5_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 116566 118145 26378803957190 38 1176000 = true := by
  decide +kernel

private theorem win5_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 118145 119723 26378803957190 38 1176000 = true := by
  decide +kernel

private theorem win5_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 119723 121301 26378803957190 38 1176000 = true := by
  decide +kernel

private theorem win5_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 54 1 1 121301 122880 26378803957190 38 1176000 = true := by
  decide +kernel

theorem windows5 : Covered plus4 minus4 fees4 1 1 1 0 1 1 105519 122880 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win5_0)
      (Fast6.window_sound rates4 win5_1))
      (Packed.join
      (Fast6.window_sound rates4 win5_2)
      (Packed.join
      (Fast6.window_sound rates4 win5_3)
      (Fast6.window_sound rates4 win5_4))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win5_5)
      (Packed.join
      (Fast6.window_sound rates4 win5_6)
      (Fast6.window_sound rates4 win5_7)))
      (Packed.join
      (Fast6.window_sound rates4 win5_8)
      (Packed.join
      (Fast6.window_sound rates4 win5_9)
      (Fast6.window_sound rates4 win5_10)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
