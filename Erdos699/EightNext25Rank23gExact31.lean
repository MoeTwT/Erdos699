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

private theorem win31_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 218444 219788 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win31_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 219788 221132 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win31_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 221132 222477 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win31_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 222477 223821 32438249546901 40 3600000 = true := by
  decide +kernel

private theorem win31_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 223821 225166 32438249546901 40 3600000 = true := by
  decide +kernel

theorem windows31 : Covered plus4 minus4 fees4 1 1 1 0 1 1 218444 225166 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win31_0)
      (Fast6.window_sound rates4 win31_1))
      (Packed.join
      (Fast6.window_sound rates4 win31_2)
      (Packed.join
      (Fast6.window_sound rates4 win31_3)
      (Fast6.window_sound rates4 win31_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
