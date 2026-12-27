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

private theorem win11_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 77889 79231 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win11_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 79231 80573 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win11_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 80573 81916 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win11_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 81916 83258 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win11_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 83258 84601 14337424851556 37 1159842 = true := by
  decide +kernel

theorem windows11 : Covered plus4 minus4 fees4 1 1 1 0 1 1 77889 84601 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win11_0)
      (Fast6.window_sound rates4 win11_1))
      (Packed.join
      (Fast6.window_sound rates4 win11_2)
      (Packed.join
      (Fast6.window_sound rates4 win11_3)
      (Fast6.window_sound rates4 win11_4))))

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
