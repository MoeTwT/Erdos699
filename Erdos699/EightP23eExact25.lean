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

private theorem win25_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 171862 173204 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win25_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 173204 174547 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win25_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 174547 175889 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win25_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 175889 177232 14337424851556 38 1159842 = true := by
  decide +kernel

private theorem win25_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 55 1 1 177232 178575 14337424851556 38 1159842 = true := by
  decide +kernel

theorem windows25 : Covered plus4 minus4 fees4 1 1 1 0 1 1 171862 178575 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win25_0)
      (Fast6.window_sound rates4 win25_1))
      (Packed.join
      (Fast6.window_sound rates4 win25_2)
      (Packed.join
      (Fast6.window_sound rates4 win25_3)
      (Fast6.window_sound rates4 win25_4))))

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
