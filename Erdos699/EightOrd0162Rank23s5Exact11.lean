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

private theorem win11_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 216214 217762 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win11_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 217762 219310 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win11_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 219310 220858 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win11_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 220858 222406 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win11_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 222406 223954 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win11_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 223954 225503 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win11_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 225503 227051 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win11_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 227051 228599 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win11_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 228599 230147 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win11_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 230147 231695 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win11_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 231695 233243 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win11_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 233243 234792 36019565295464 40 3600000 = true := by
  decide +kernel

theorem windows11 : Covered plus4 minus4 fees4 1 1 1 0 1 1 216214 234792 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
