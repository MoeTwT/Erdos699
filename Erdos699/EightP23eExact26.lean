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

private theorem win26_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 178575 179917 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win26_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 179917 181259 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win26_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 181259 182602 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win26_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 182602 183944 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win26_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 183944 185287 14337424851556 38 1159842 = true := by
  decide +kernel

theorem windows26 : Covered plus4 minus4 fees4 1 1 1 0 1 1 178575 185287 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win26_0)
      (Fast6.window_sound rates4 win26_1))
      (Packed.join
      (Fast6.window_sound rates4 win26_2)
      (Packed.join
      (Fast6.window_sound rates4 win26_3)
      (Fast6.window_sound rates4 win26_4))))

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
