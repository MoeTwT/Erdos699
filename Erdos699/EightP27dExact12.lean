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

private theorem win12_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 85961 87313 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win12_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 87313 88666 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win12_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 88666 90019 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win12_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 90019 91372 16182497442575 37 1176000 = true := by
  decide +kernel

private theorem win12_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 91372 92725 16182497442575 37 1176000 = true := by
  decide +kernel

theorem windows12 : Covered plus4 minus4 fees4 1 1 1 0 1 1 85961 92725 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win12_0)
      (Fast6.window_sound rates4 win12_1))
      (Packed.join
      (Fast6.window_sound rates4 win12_2)
      (Packed.join
      (Fast6.window_sound rates4 win12_3)
      (Fast6.window_sound rates4 win12_4))))

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
