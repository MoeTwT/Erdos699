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

private theorem win15_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 290524 292072 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win15_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 292072 293620 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win15_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 293620 295168 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win15_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 295168 296716 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win15_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 296716 298264 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win15_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 298264 299813 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win15_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 299813 301361 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win15_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 301361 302909 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win15_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 58 1 1 302909 304457 36019565295464 40 3600000 = true := by
  decide +kernel

private theorem win15_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 304457 306005 36019565295464 41 3600000 = true := by
  decide +kernel

private theorem win15_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 306005 307553 36019565295464 41 3600000 = true := by
  decide +kernel

private theorem win15_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 59 1 1 307553 309102 36019565295464 41 3600000 = true := by
  decide +kernel

theorem windows15 : Covered plus4 minus4 fees4 1 1 1 0 1 1 290524 309102 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win15_0)
      (Packed.join
      (Fast6.window_sound rates4 win15_1)
      (Fast6.window_sound rates4 win15_2)))
      (Packed.join
      (Fast6.window_sound rates4 win15_3)
      (Packed.join
      (Fast6.window_sound rates4 win15_4)
      (Fast6.window_sound rates4 win15_5))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win15_6)
      (Packed.join
      (Fast6.window_sound rates4 win15_7)
      (Fast6.window_sound rates4 win15_8)))
      (Packed.join
      (Fast6.window_sound rates4 win15_9)
      (Packed.join
      (Fast6.window_sound rates4 win15_10)
      (Fast6.window_sound rates4 win15_11)))))

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
