module

public import Erdos699.EightNeighbor57RankDWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Neighbor57RankDFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win0_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 46 1 1 7668 9178 20568959627640 33 485282 = true := by
  decide +kernel

private theorem win0_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 46 1 1 9178 10689 20568959627640 33 485282 = true := by
  decide +kernel

private theorem win0_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 46 1 1 10689 12199 20568959627640 33 485282 = true := by
  decide +kernel

private theorem win0_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 46 1 1 12199 13710 20568959627640 33 485282 = true := by
  decide +kernel

private theorem win0_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 46 1 1 13710 15221 20568959627640 33 485282 = true := by
  decide +kernel

private theorem win0_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 15221 16731 20568959627640 33 485282 = true := by
  decide +kernel

private theorem win0_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 16731 18242 20568959627640 34 485282 = true := by
  decide +kernel

private theorem win0_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 18242 19752 20568959627640 34 485282 = true := by
  decide +kernel

private theorem win0_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 19752 21263 20568959627640 34 485282 = true := by
  decide +kernel

private theorem win0_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 21263 22774 20568959627640 34 485282 = true := by
  decide +kernel

theorem windows0 : Covered plus4 minus4 fees4 1 1 1 0 1 1 7668 22774 :=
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
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 22774 24284 20568959627640 34 485282 = true := by
  decide +kernel

private theorem win1_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 24284 25795 20568959627640 34 485282 = true := by
  decide +kernel

private theorem win1_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 25795 27305 20568959627640 34 485282 = true := by
  decide +kernel

private theorem win1_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 27305 28816 20568959627640 34 485282 = true := by
  decide +kernel

private theorem win1_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 28816 30327 20568959627640 34 485282 = true := by
  decide +kernel

private theorem win1_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 30327 31837 20568959627640 34 485282 = true := by
  decide +kernel

private theorem win1_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 31837 33348 20568959627640 34 485282 = true := by
  decide +kernel

private theorem win1_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 33348 34858 20568959627640 34 485282 = true := by
  decide +kernel

private theorem win1_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 34858 36369 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win1_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 36369 37880 20568959627640 35 485282 = true := by
  decide +kernel

theorem windows1 : Covered plus4 minus4 fees4 1 1 1 0 1 1 22774 37880 :=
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
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 37880 39390 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win2_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 39390 40901 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win2_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 40901 42411 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win2_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 42411 43922 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win2_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 43922 45433 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win2_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 45433 46943 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win2_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 46943 48454 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win2_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 48454 49964 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win2_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 49964 51475 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win2_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 51475 52986 20568959627640 35 485282 = true := by
  decide +kernel

theorem windows2 : Covered plus4 minus4 fees4 1 1 1 0 1 1 37880 52986 :=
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
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 52986 54496 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win3_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 54496 56007 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win3_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 56007 57517 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win3_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 57517 59028 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win3_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 59028 60539 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win3_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 60539 62049 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win3_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 62049 63560 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win3_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 63560 65070 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win3_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 65070 66581 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win3_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 66581 68092 20568959627640 35 485282 = true := by
  decide +kernel

theorem windows3 : Covered plus4 minus4 fees4 1 1 1 0 1 1 52986 68092 :=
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

open Seven.Analytic.Packed

private theorem win4_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 68092 69602 20568959627640 35 485282 = true := by
  decide +kernel

private theorem win4_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 69602 71113 20568959627640 36 485282 = true := by
  decide +kernel

private theorem win4_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 71113 72623 20568959627640 36 485282 = true := by
  decide +kernel

private theorem win4_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 72623 74134 20568959627640 36 485282 = true := by
  decide +kernel

private theorem win4_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 74134 75645 20568959627640 36 485282 = true := by
  decide +kernel

private theorem win4_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 75645 77155 20568959627640 36 485282 = true := by
  decide +kernel

private theorem win4_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 77155 78666 20568959627640 36 485282 = true := by
  decide +kernel

private theorem win4_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 78666 80176 20568959627640 36 485282 = true := by
  decide +kernel

private theorem win4_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 80176 81687 20568959627640 36 485282 = true := by
  decide +kernel

private theorem win4_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 81687 83198 20568959627640 36 485282 = true := by
  decide +kernel

theorem windows4 : Covered plus4 minus4 fees4 1 1 1 0 1 1 68092 83198 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win4_0)
      (Fast6.window_sound rates4 win4_1))
      (Packed.join
      (Fast6.window_sound rates4 win4_2)
      (Packed.join
      (Fast6.window_sound rates4 win4_3)
      (Fast6.window_sound rates4 win4_4))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win4_5)
      (Fast6.window_sound rates4 win4_6))
      (Packed.join
      (Fast6.window_sound rates4 win4_7)
      (Packed.join
      (Fast6.window_sound rates4 win4_8)
      (Fast6.window_sound rates4 win4_9)))))

open Seven.Analytic.Packed

private theorem win5_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 83198 84708 20568959627640 36 485282 = true := by
  decide +kernel

private theorem win5_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 84708 86219 20568959627640 36 485282 = true := by
  decide +kernel

private theorem win5_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 86219 87729 20568959627640 36 485282 = true := by
  decide +kernel

private theorem win5_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 87729 89240 20568959627640 36 485282 = true := by
  decide +kernel

private theorem win5_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 89240 90751 20568959627640 36 485282 = true := by
  decide +kernel

private theorem win5_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 90751 92261 20568959627640 36 485282 = true := by
  decide +kernel

private theorem win5_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 92261 93772 20568959627640 36 485282 = true := by
  decide +kernel

private theorem win5_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 93772 95282 20568959627640 36 485282 = true := by
  decide +kernel

private theorem win5_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 95282 96793 20568959627640 36 485282 = true := by
  decide +kernel

private theorem win5_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 96793 98304 20568959627640 36 485282 = true := by
  decide +kernel

theorem windows5 : Covered plus4 minus4 fees4 1 1 1 0 1 1 83198 98304 :=
  (Packed.join
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win5_0)
      (Fast6.window_sound rates4 win5_1))
      (Packed.join
      (Fast6.window_sound rates4 win5_2)
      (Packed.join
      (Fast6.window_sound rates4 win5_3)
      (Fast6.window_sound rates4 win5_4))))
      (Packed.join
      (Packed.join
      (Fast6.window_sound rates4 win5_5)
      (Fast6.window_sound rates4 win5_6))
      (Packed.join
      (Fast6.window_sound rates4 win5_7)
      (Packed.join
      (Fast6.window_sound rates4 win5_8)
      (Fast6.window_sound rates4 win5_9)))))

end Erdos699.Peaks.Eight.FourPoint.Neighbor57RankDFloor
