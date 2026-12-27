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

private theorem win5_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 37614 38956 14337424851556 36 1159842 = true := by
  decide +kernel

private theorem win5_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 38956 40299 14337424851556 36 1159842 = true := by
  decide +kernel

private theorem win5_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 40299 41641 14337424851556 36 1159842 = true := by
  decide +kernel

private theorem win5_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 41641 42984 14337424851556 36 1159842 = true := by
  decide +kernel

private theorem win5_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 42984 44327 14337424851556 36 1159842 = true := by
  decide +kernel

theorem windows5 : Covered plus4 minus4 fees4 1 1 1 0 1 1 37614 44327 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win5_0)
      (Fast6.window_sound rates4 win5_1))
      (Packed.join
      (Fast6.window_sound rates4 win5_2)
      (Packed.join
      (Fast6.window_sound rates4 win5_3)
      (Fast6.window_sound rates4 win5_4))))

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
