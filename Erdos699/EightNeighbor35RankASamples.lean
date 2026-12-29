module

public import Erdos699.EightNeighbor35RankAWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Neighbor35RankAFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win0_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 45 1 1 7163 8622 16701304250508 31 229600 = true := by
  decide +kernel

private theorem win0_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 45 1 1 8622 10081 16701304250508 32 229600 = true := by
  decide +kernel

private theorem win0_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 45 1 1 10081 11540 16701304250508 32 229600 = true := by
  decide +kernel

private theorem win0_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 45 1 1 11540 13000 16701304250508 32 229600 = true := by
  decide +kernel

private theorem win0_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 45 1 1 13000 14459 16701304250508 32 229600 = true := by
  decide +kernel

private theorem win0_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 45 1 1 14459 15918 16701304250508 32 229600 = true := by
  decide +kernel

private theorem win0_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 46 1 1 15918 17378 16701304250508 32 229600 = true := by
  decide +kernel

private theorem win0_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 17378 18837 16701304250508 33 229600 = true := by
  decide +kernel

private theorem win0_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 18837 20296 16701304250508 33 229600 = true := by
  decide +kernel

private theorem win0_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 20296 21756 16701304250508 33 229600 = true := by
  decide +kernel

theorem windows0 : Covered plus4 minus4 fees4 1 1 1 0 1 1 7163 21756 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_0)
      (Fast6.window_sound rates4 win0_1))
      (Packed.join
      (Fast6.window_sound rates4 win0_2)
      (Packed.join
      (Fast6.window_sound rates4 win0_3)
      (Fast6.window_sound rates4 win0_4))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win0_5)
      (Fast6.window_sound rates4 win0_6))
      (Packed.join
      (Fast6.window_sound rates4 win0_7)
      (Packed.join
      (Fast6.window_sound rates4 win0_8)
      (Fast6.window_sound rates4 win0_9)))))

open Seven.Analytic.Packed

private theorem win1_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 21756 23215 16701304250508 33 229600 = true := by
  decide +kernel

private theorem win1_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 23215 24674 16701304250508 33 229600 = true := by
  decide +kernel

private theorem win1_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 24674 26133 16701304250508 33 229600 = true := by
  decide +kernel

private theorem win1_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 26133 27593 16701304250508 33 229600 = true := by
  decide +kernel

private theorem win1_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 27593 29052 16701304250508 33 229600 = true := by
  decide +kernel

private theorem win1_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 29052 30511 16701304250508 33 229600 = true := by
  decide +kernel

private theorem win1_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 30511 31971 16701304250508 33 229600 = true := by
  decide +kernel

private theorem win1_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 31971 33430 16701304250508 33 229600 = true := by
  decide +kernel

private theorem win1_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 33430 34889 16701304250508 33 229600 = true := by
  decide +kernel

private theorem win1_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 34889 36349 16701304250508 33 229600 = true := by
  decide +kernel

theorem windows1 : Covered plus4 minus4 fees4 1 1 1 0 1 1 21756 36349 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win1_0)
      (Fast6.window_sound rates4 win1_1))
      (Packed.join
      (Fast6.window_sound rates4 win1_2)
      (Packed.join
      (Fast6.window_sound rates4 win1_3)
      (Fast6.window_sound rates4 win1_4))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win1_5)
      (Fast6.window_sound rates4 win1_6))
      (Packed.join
      (Fast6.window_sound rates4 win1_7)
      (Packed.join
      (Fast6.window_sound rates4 win1_8)
      (Fast6.window_sound rates4 win1_9)))))

open Seven.Analytic.Packed

private theorem win2_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 36349 37808 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win2_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 37808 39267 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win2_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 39267 40726 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win2_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 40726 42186 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win2_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 42186 43645 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win2_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 43645 45104 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win2_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 45104 46564 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win2_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 46564 48023 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win2_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 48023 49482 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win2_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 49482 50942 16701304250508 34 229600 = true := by
  decide +kernel

theorem windows2 : Covered plus4 minus4 fees4 1 1 1 0 1 1 36349 50942 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win2_0)
      (Fast6.window_sound rates4 win2_1))
      (Packed.join
      (Fast6.window_sound rates4 win2_2)
      (Packed.join
      (Fast6.window_sound rates4 win2_3)
      (Fast6.window_sound rates4 win2_4))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win2_5)
      (Fast6.window_sound rates4 win2_6))
      (Packed.join
      (Fast6.window_sound rates4 win2_7)
      (Packed.join
      (Fast6.window_sound rates4 win2_8)
      (Fast6.window_sound rates4 win2_9)))))

open Seven.Analytic.Packed

private theorem win3_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 50942 52401 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win3_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 52401 53860 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win3_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 53860 55320 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win3_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 55320 56779 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win3_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 56779 58239 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win3_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 58239 59698 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win3_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 59698 61157 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win3_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 61157 62617 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win3_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 62617 64076 16701304250508 34 229600 = true := by
  decide +kernel

private theorem win3_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 64076 65536 16701304250508 34 229600 = true := by
  decide +kernel

theorem windows3 : Covered plus4 minus4 fees4 1 1 1 0 1 1 50942 65536 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win3_0)
      (Fast6.window_sound rates4 win3_1))
      (Packed.join
      (Fast6.window_sound rates4 win3_2)
      (Packed.join
      (Fast6.window_sound rates4 win3_3)
      (Fast6.window_sound rates4 win3_4))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win3_5)
      (Fast6.window_sound rates4 win3_6))
      (Packed.join
      (Fast6.window_sound rates4 win3_7)
      (Packed.join
      (Fast6.window_sound rates4 win3_8)
      (Fast6.window_sound rates4 win3_9)))))

end Erdos699.Peaks.Eight.FourPoint.Neighbor35RankAFloor
