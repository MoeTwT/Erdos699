module

public import Erdos699.EightP23eWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23eFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win9_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 64464 65806 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win9_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 65806 67148 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win9_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 67148 68491 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win9_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 68491 69833 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win9_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 69833 71176 14337424851556 37 1159842 = true := by
  decide +kernel

theorem windows9 : Covered plus4 minus4 fees4 1 1 1 0 1 1 64464 71176 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win9_0)
      (Fast6.window_sound rates4 win9_1))
      (Packed.join
      (Fast6.window_sound rates4 win9_2)
      (Packed.join
      (Fast6.window_sound rates4 win9_3)
      (Fast6.window_sound rates4 win9_4))))

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
