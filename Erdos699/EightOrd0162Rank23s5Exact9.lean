module

public import Erdos699.EightOrd0162Rank23s5Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win9_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 179059 180607 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win9_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 180607 182155 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win9_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 182155 183703 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win9_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 183703 185251 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win9_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 185251 186799 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win9_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 186799 188347 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win9_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 188347 189895 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win9_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 189895 191443 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win9_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 191443 192991 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win9_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 192991 194539 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win9_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 194539 196087 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win9_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 196087 197636 36019565295464 40 3600000 = true := by
  decide +kernel

theorem windows9 : Covered plus4 minus4 fees4 1 1 1 0 1 1 179059 197636 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win9_0)
      (Packed.join
      (Fast6.window_sound rates4 win9_1)
      (Fast6.window_sound rates4 win9_2)))
      (Packed.join
      (Fast6.window_sound rates4 win9_3)
      (Packed.join
      (Fast6.window_sound rates4 win9_4)
      (Fast6.window_sound rates4 win9_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win9_6)
      (Packed.join
      (Fast6.window_sound rates4 win9_7)
      (Fast6.window_sound rates4 win9_8)))
      (Packed.join
      (Fast6.window_sound rates4 win9_9)
      (Packed.join
      (Fast6.window_sound rates4 win9_10)
      (Fast6.window_sound rates4 win9_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
