module

public import Erdos699.EightNext25Rank23hWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win25_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 181810 183161 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win25_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 183161 184512 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win25_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 184512 185863 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win25_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 185863 187214 36917140067140 40 3586198 = true := by
  decide +kernel

private theorem win25_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 187214 188565 36917140067140 40 3586198 = true := by
  decide +kernel

theorem windows25 : Covered plus4 minus4 fees4 1 1 1 0 1 1 181810 188565 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win25_0)
      (Fast6.window_sound rates4 win25_1))
      (Packed.join
      (Fast6.window_sound rates4 win25_2)
      (Packed.join
      (Fast6.window_sound rates4 win25_3)
      (Fast6.window_sound rates4 win25_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
