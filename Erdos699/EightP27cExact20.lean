module

public import Erdos699.EightP27cWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27cFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win20_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 146913 148250 28892186357591 38 1176000 = true := by
  decide +kernel

private theorem win20_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 148250 149587 28892186357591 38 1176000 = true := by
  decide +kernel

private theorem win20_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 149587 150925 28892186357591 38 1176000 = true := by
  decide +kernel

private theorem win20_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 150925 152262 28892186357591 38 1176000 = true := by
  decide +kernel

private theorem win20_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 152262 153600 28892186357591 38 1176000 = true := by
  decide +kernel

theorem windows20 : Covered plus4 minus4 fees4 1 1 1 0 1 1 146913 153600 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win20_0)
      (Fast6.window_sound rates4 win20_1))
      (Packed.join
      (Fast6.window_sound rates4 win20_2)
      (Packed.join
      (Fast6.window_sound rates4 win20_3)
      (Fast6.window_sound rates4 win20_4))))

end Erdos699.Peaks.Eight.FourPoint.P27cFloor
