module

public import Erdos699.EightNext25Rank23gWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win25_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 178112 179456 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win25_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 179456 180800 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win25_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 180800 182145 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win25_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 182145 183489 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win25_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 183489 184834 32438249546901 40 3600000 = true := by
  decide +kernel

theorem windows25 : Covered plus4 minus4 fees4 1 1 1 0 1 1 178112 184834 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win25_0)
      (Fast6.window_sound rates4 win25_1))
      (Packed.join
      (Fast6.window_sound rates4 win25_2)
      (Packed.join
      (Fast6.window_sound rates4 win25_3)
      (Fast6.window_sound rates4 win25_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
