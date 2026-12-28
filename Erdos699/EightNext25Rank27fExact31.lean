module

public import Erdos699.EightNext25Rank27fWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win31_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 217935 219283 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win31_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 219283 220631 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win31_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 220631 221980 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win31_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 221980 223328 29459625035212 40 3600000 = true := by
  decide +kernel

private theorem win31_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 223328 224677 29459625035212 40 3600000 = true := by
  decide +kernel

theorem windows31 : Covered plus4 minus4 fees4 1 1 1 0 1 1 217935 224677 :=
  (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win31_0)
      (Fast6.window_sound rates4 win31_1))
      (Packed.join
      (Fast6.window_sound rates4 win31_2)
      (Packed.join
      (Fast6.window_sound rates4 win31_3)
      (Fast6.window_sound rates4 win31_4))))

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
