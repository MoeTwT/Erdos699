module

public import Erdos699.EightNeighbor35RankBWeights

/-!
# Integer samples of the weighted floor sum
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Neighbor35RankBFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

open Seven.Analytic.Packed

private theorem win0_0 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 46 1 1 8970 10458 22350041670097 33 493000 = true := by
  decide +kernel

private theorem win0_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 46 1 1 10458 11947 22350041670097 33 493000 = true := by
  decide +kernel

private theorem win0_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 46 1 1 11947 13436 22350041670097 33 493000 = true := by
  decide +kernel

private theorem win0_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 46 1 1 13436 14925 22350041670097 33 493000 = true := by
  decide +kernel

private theorem win0_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 47 1 1 14925 16414 22350041670097 33 493000 = true := by
  decide +kernel

private theorem win0_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 16414 17903 22350041670097 34 493000 = true := by
  decide +kernel

private theorem win0_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 17903 19392 22350041670097 34 493000 = true := by
  decide +kernel

private theorem win0_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 19392 20881 22350041670097 34 493000 = true := by
  decide +kernel

private theorem win0_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 20881 22370 22350041670097 34 493000 = true := by
  decide +kernel

private theorem win0_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 22370 23859 22350041670097 34 493000 = true := by
  decide +kernel

theorem windows0 : Covered plus4 minus4 fees4 1 1 1 0 1 1 8970 23859 :=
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
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 23859 25347 22350041670097 34 493000 = true := by
  decide +kernel

private theorem win1_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 25347 26836 22350041670097 34 493000 = true := by
  decide +kernel

private theorem win1_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 26836 28325 22350041670097 34 493000 = true := by
  decide +kernel

private theorem win1_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 28325 29814 22350041670097 34 493000 = true := by
  decide +kernel

private theorem win1_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 48 1 1 29814 31303 22350041670097 34 493000 = true := by
  decide +kernel

private theorem win1_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 31303 32792 22350041670097 34 493000 = true := by
  decide +kernel

private theorem win1_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 49 1 1 32792 34281 22350041670097 34 493000 = true := by
  decide +kernel

private theorem win1_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 34281 35770 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win1_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 35770 37259 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win1_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 37259 38748 22350041670097 35 493000 = true := by
  decide +kernel

theorem windows1 : Covered plus4 minus4 fees4 1 1 1 0 1 1 23859 38748 :=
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
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 38748 40236 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win2_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 40236 41725 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win2_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 41725 43214 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win2_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 43214 44703 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win2_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 44703 46192 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win2_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 46192 47681 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win2_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 47681 49170 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win2_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 49170 50659 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win2_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 50659 52148 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win2_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 52148 53637 22350041670097 35 493000 = true := by
  decide +kernel

theorem windows2 : Covered plus4 minus4 fees4 1 1 1 0 1 1 38748 53637 :=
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
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 53637 55125 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win3_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 55125 56614 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win3_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 56614 58103 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win3_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 58103 59592 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win3_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 59592 61081 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win3_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 61081 62570 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win3_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 50 1 1 62570 64059 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win3_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 64059 65548 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win3_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 65548 67037 22350041670097 35 493000 = true := by
  decide +kernel

private theorem win3_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 51 1 1 67037 68526 22350041670097 35 493000 = true := by
  decide +kernel

theorem windows3 : Covered plus4 minus4 fees4 1 1 1 0 1 1 53637 68526 :=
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
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 68526 70014 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win4_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 70014 71503 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win4_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 71503 72992 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win4_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 72992 74481 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win4_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 74481 75970 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win4_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 75970 77459 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win4_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 77459 78948 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win4_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 78948 80437 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win4_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 80437 81926 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win4_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 81926 83415 22350041670097 36 493000 = true := by
  decide +kernel

theorem windows4 : Covered plus4 minus4 fees4 1 1 1 0 1 1 68526 83415 :=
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
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 83415 84903 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win5_1 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 84903 86392 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win5_2 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 86392 87881 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win5_3 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 87881 89370 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win5_4 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 89370 90859 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win5_5 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 90859 92348 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win5_6 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 92348 93837 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win5_7 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 93837 95326 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win5_8 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 95326 96815 22350041670097 36 493000 = true := by
  decide +kernel

private theorem win5_9 :
    Fast6.window plus4 minus4 fees4 1 1 1 0 52 1 1 96815 98304 22350041670097 36 493000 = true := by
  decide +kernel

theorem windows5 : Covered plus4 minus4 fees4 1 1 1 0 1 1 83415 98304 :=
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

end Erdos699.Peaks.Eight.FourPoint.Neighbor35RankBFloor
