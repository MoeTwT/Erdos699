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

private theorem win3_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 70797 72375 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win3_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 72375 73953 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win3_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 73953 75531 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win3_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 75531 77110 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win3_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 77110 78688 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win3_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 78688 80266 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win3_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 80266 81844 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win3_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 81844 83423 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win3_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 83423 85001 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win3_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 85001 86579 26378803957190 37 1176000 = true := by
  decide +kernel

private theorem win3_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 86579 88158 26378803957190 37 1176000 = true := by
  decide +kernel

theorem windows3 : Covered plus4 minus4 fees4 1 1 1 0 1 1 70797 88158 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win3_0)
      (Fast6.window_sound rates4 win3_1))
      (Packed.join
      (Fast6.window_sound rates4 win3_2)
      (Packed.join
      (Fast6.window_sound rates4 win3_3)
      (Fast6.window_sound rates4 win3_4))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win3_5)
      (Packed.join
      (Fast6.window_sound rates4 win3_6)
      (Fast6.window_sound rates4 win3_7)))
      (Packed.join
      (Fast6.window_sound rates4 win3_8)
      (Packed.join
      (Fast6.window_sound rates4 win3_9)
      (Fast6.window_sound rates4 win3_10)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
