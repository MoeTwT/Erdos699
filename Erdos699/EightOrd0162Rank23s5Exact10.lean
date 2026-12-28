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

private theorem win10_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 197636 199184 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win10_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 199184 200732 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win10_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 200732 202280 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win10_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 202280 203828 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win10_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 203828 205376 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win10_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 205376 206925 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win10_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 206925 208473 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win10_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 208473 210021 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win10_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 210021 211569 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win10_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 211569 213117 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win10_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 213117 214665 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win10_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 57 1 1 214665 216214 36019565295464 40 3600000 = true := by
  decide +kernel

theorem windows10 : Covered plus4 minus4 fees4 1 1 1 0 1 1 197636 216214 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win10_0)
      (Packed.join
      (Fast6.window_sound rates4 win10_1)
      (Fast6.window_sound rates4 win10_2)))
      (Packed.join
      (Fast6.window_sound rates4 win10_3)
      (Packed.join
      (Fast6.window_sound rates4 win10_4)
      (Fast6.window_sound rates4 win10_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win10_6)
      (Packed.join
      (Fast6.window_sound rates4 win10_7)
      (Fast6.window_sound rates4 win10_8)))
      (Packed.join
      (Fast6.window_sound rates4 win10_9)
      (Packed.join
      (Fast6.window_sound rates4 win10_10)
      (Fast6.window_sound rates4 win10_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
