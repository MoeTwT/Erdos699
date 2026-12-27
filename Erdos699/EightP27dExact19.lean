module

public import Erdos699.EightP27dWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27dFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win19_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 133308 134660 16182497442575 38 1176000 = true := by
  decide +kernel

private theorem win19_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 134660 136013 16182497442575 38 1176000 = true := by
  decide +kernel

private theorem win19_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 136013 137366 16182497442575 38 1176000 = true := by
  decide +kernel

private theorem win19_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 137366 138719 16182497442575 38 1176000 = true := by
  decide +kernel

private theorem win19_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 138719 140072 16182497442575 38 1176000 = true := by
  decide +kernel

theorem windows19 : Covered plus4 minus4 fees4 1 1 1 0 1 1 133308 140072 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win19_0)
      (Fast6.window_sound rates4 win19_1))
      (Packed.join
      (Fast6.window_sound rates4 win19_2)
      (Packed.join
      (Fast6.window_sound rates4 win19_3)
      (Fast6.window_sound rates4 win19_4))))

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
