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

private theorem win24_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 165150 166492 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win24_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 166492 167834 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win24_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 167834 169177 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win24_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 169177 170519 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win24_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 170519 171862 14337424851556 38 1159842 = true := by
  decide +kernel

theorem windows24 : Covered plus4 minus4 fees4 1 1 1 0 1 1 165150 171862 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win24_0)
      (Fast6.window_sound rates4 win24_1))
      (Packed.join
      (Fast6.window_sound rates4 win24_2)
      (Packed.join
      (Fast6.window_sound rates4 win24_3)
      (Fast6.window_sound rates4 win24_4))))

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
