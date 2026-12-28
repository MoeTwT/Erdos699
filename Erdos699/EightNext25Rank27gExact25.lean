module

public import Erdos699.EightNext25Rank27gWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win25_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 174126 175468 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win25_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 175468 176810 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win25_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 176810 178152 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win25_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 178152 179494 22078072664613 39 2560000 = true := by
  decide +kernel

private theorem win25_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 56 1 1 179494 180836 22078072664613 39 2560000 = true := by
  decide +kernel

theorem windows25 : Covered plus4 minus4 fees4 1 1 1 0 1 1 174126 180836 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win25_0)
      (Fast6.window_sound rates4 win25_1))
      (Packed.join
      (Fast6.window_sound rates4 win25_2)
      (Packed.join
      (Fast6.window_sound rates4 win25_3)
      (Fast6.window_sound rates4 win25_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
