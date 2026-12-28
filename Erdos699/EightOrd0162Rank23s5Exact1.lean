module

public import Erdos699.EightOrd0162Rank23s5Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win1_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 30438 31986 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem win1_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 31986 33534 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem win1_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 33534 35082 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem win1_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 35082 36630 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem win1_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 36630 38178 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win1_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 38178 39727 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win1_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 39727 41275 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win1_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 41275 42823 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win1_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 42823 44371 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win1_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 44371 45919 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win1_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 45919 47467 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem win1_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 53 1 1 47467 49016 36019565295464 38 3600000 = true := by
  decide +kernel

theorem windows1 : Covered plus4 minus4 fees4 1 1 1 0 1 1 30438 49016 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win1_0)
      (Packed.join
      (Fast6.window_sound rates4 win1_1)
      (Fast6.window_sound rates4 win1_2)))
      (Packed.join
      (Fast6.window_sound rates4 win1_3)
      (Packed.join
      (Fast6.window_sound rates4 win1_4)
      (Fast6.window_sound rates4 win1_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win1_6)
      (Packed.join
      (Fast6.window_sound rates4 win1_7)
      (Fast6.window_sound rates4 win1_8)))
      (Packed.join
      (Fast6.window_sound rates4 win1_9)
      (Packed.join
      (Fast6.window_sound rates4 win1_10)
      (Fast6.window_sound rates4 win1_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
