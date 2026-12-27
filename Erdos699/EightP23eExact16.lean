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

private theorem win16_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 111451 112793 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win16_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 112793 114135 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win16_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 114135 115478 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win16_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 115478 116820 14337424851556 37 1159842 = true := by
  decide +kernel

private theorem win16_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 116820 118163 14337424851556 37 1159842 = true := by
  decide +kernel

theorem windows16 : Covered plus4 minus4 fees4 1 1 1 0 1 1 111451 118163 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win16_0)
      (Fast6.window_sound rates4 win16_1))
      (Packed.join
      (Fast6.window_sound rates4 win16_2)
      (Packed.join
      (Fast6.window_sound rates4 win16_3)
      (Fast6.window_sound rates4 win16_4))))

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
