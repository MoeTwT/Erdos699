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

private theorem win13_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 100111 101448 28892186357591 37 1176000 = true := by
  decide +kernel

private theorem win13_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 101448 102785 28892186357591 37 1176000 = true := by
  decide +kernel

private theorem win13_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 102785 104122 28892186357591 37 1176000 = true := by
  decide +kernel

private theorem win13_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 104122 105459 28892186357591 37 1176000 = true := by
  decide +kernel

private theorem win13_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 105459 106797 28892186357591 37 1176000 = true := by
  decide +kernel

theorem windows13 : Covered plus4 minus4 fees4 1 1 1 0 1 1 100111 106797 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win13_0)
      (Fast6.window_sound rates4 win13_1))
      (Packed.join
      (Fast6.window_sound rates4 win13_2)
      (Packed.join
      (Fast6.window_sound rates4 win13_3)
      (Fast6.window_sound rates4 win13_4))))

end Erdos699.Peaks.Eight.FourPoint.P27cFloor
