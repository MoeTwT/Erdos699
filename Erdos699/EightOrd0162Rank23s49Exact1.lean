module

public import Erdos699.EightOrd0162Rank23s49Weights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s49Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win1_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 23039 24520 16731465079171 35 1170589 = true := by
  decide +kernel

private theorem win1_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 24520 26001 16731465079171 35 1170589 = true := by
  decide +kernel

private theorem win1_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 26001 27482 16731465079171 35 1170589 = true := by
  decide +kernel

private theorem win1_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 27482 28963 16731465079171 35 1170589 = true := by
  decide +kernel

private theorem win1_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 28963 30444 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win1_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 30444 31926 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win1_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 31926 33407 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win1_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 33407 34888 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win1_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 34888 36369 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win1_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 36369 37850 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win1_10 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 37850 39331 16731465079171 36 1170589 = true := by
  decide +kernel

private theorem win1_11 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 39331 40813 16731465079171 36 1170589 = true := by
  decide +kernel

theorem windows1 : Covered plus4 minus4 fees4 1 1 1 0 1 1 23039 40813 :=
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

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s49Floor
