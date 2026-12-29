module

public import Erdos699.EightNeighbor35RankBWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Neighbor35RankBFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate0xpart0 :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0xpart0 :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced0 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1893300531 22350041670097 493000 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 8 12288 13653 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band0_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 8 13653 15018 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band0_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 50 8 15018 16384 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band0_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 8 16384 17749 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band0_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 8 17749 19114 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band0_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 8 19114 20480 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band0_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 8 20480 21845 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band0_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 8 21845 23210 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band0_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 8 23210 24576 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem strip0 : Bands.Band plus4 minus4 fees4 0 98304 196608 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=8)
      (by decide) (l:=98304) (h:=109224) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced0 band0_0))
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=8)
      (by decide) (l:=109224) (h:=120144) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced0 band0_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=8)
      (by decide) (l:=120144) (h:=131072) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced0 band0_2))
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=8)
      (by decide) (l:=131072) (h:=141992) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced0 band0_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=8)
      (by decide) (l:=141992) (h:=152912) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced0 band0_4))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=8)
      (by decide) (l:=152912) (h:=163840) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced0 band0_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=8)
      (by decide) (l:=163840) (h:=174760) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced0 band0_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=8)
      (by decide) (l:=174760) (h:=185680) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced0 band0_7))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=8)
      (by decide) (l:=185680) (h:=196608) rfl rfl plus4Rate0xpart0 minus4Rate0xpart0
      (Fast6.endpoints reduced0 band0_8))))))

theorem wide0 : Bands.Band plus4 minus4 fees4 0 98304 196608 :=
  strip0

private theorem plus4Rate0xpart1 :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0xpart1 :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced1 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1893300531 22350041670097 493000 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 50 16 12288 13653 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band1_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 50 16 13653 15018 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band1_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 16 15018 16384 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band1_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 16 16384 17749 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band1_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 16 17749 19114 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band1_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 16 19114 20480 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band1_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 16 20480 21845 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band1_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 16 21845 23210 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band1_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 16 23210 24576 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem strip1 : Bands.Band plus4 minus4 fees4 0 196608 393216 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=16)
      (by decide) (l:=196608) (h:=218448) rfl rfl plus4Rate0xpart1 minus4Rate0xpart1
      (Fast6.endpoints reduced1 band1_0))
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=16)
      (by decide) (l:=218448) (h:=240288) rfl rfl plus4Rate0xpart1 minus4Rate0xpart1
      (Fast6.endpoints reduced1 band1_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=16)
      (by decide) (l:=240288) (h:=262144) rfl rfl plus4Rate0xpart1 minus4Rate0xpart1
      (Fast6.endpoints reduced1 band1_2))
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=16)
      (by decide) (l:=262144) (h:=283984) rfl rfl plus4Rate0xpart1 minus4Rate0xpart1
      (Fast6.endpoints reduced1 band1_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=16)
      (by decide) (l:=283984) (h:=305824) rfl rfl plus4Rate0xpart1 minus4Rate0xpart1
      (Fast6.endpoints reduced1 band1_4))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=16)
      (by decide) (l:=305824) (h:=327680) rfl rfl plus4Rate0xpart1 minus4Rate0xpart1
      (Fast6.endpoints reduced1 band1_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=16)
      (by decide) (l:=327680) (h:=349520) rfl rfl plus4Rate0xpart1 minus4Rate0xpart1
      (Fast6.endpoints reduced1 band1_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=16)
      (by decide) (l:=349520) (h:=371360) rfl rfl plus4Rate0xpart1 minus4Rate0xpart1
      (Fast6.endpoints reduced1 band1_7))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=16)
      (by decide) (l:=371360) (h:=393216) rfl rfl plus4Rate0xpart1 minus4Rate0xpart1
      (Fast6.endpoints reduced1 band1_8))))))

theorem wide1 : Bands.Band plus4 minus4 fees4 0 196608 393216 :=
  strip1

private theorem plus4Rate0xpart2 :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0xpart2 :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced2 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1893300531 22350041670097 493000 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 32 12288 13653 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band2_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 32 13653 15018 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band2_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 32 15018 16384 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band2_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 32 16384 17749 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band2_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 32 17749 19114 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band2_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 32 19114 20480 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band2_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 32 20480 21845 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band2_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 32 21845 23210 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band2_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 32 23210 24576 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 393216 786432 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=32)
      (by decide) (l:=393216) (h:=436896) rfl rfl plus4Rate0xpart2 minus4Rate0xpart2
      (Fast6.endpoints reduced2 band2_0))
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=32)
      (by decide) (l:=436896) (h:=480576) rfl rfl plus4Rate0xpart2 minus4Rate0xpart2
      (Fast6.endpoints reduced2 band2_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=32)
      (by decide) (l:=480576) (h:=524288) rfl rfl plus4Rate0xpart2 minus4Rate0xpart2
      (Fast6.endpoints reduced2 band2_2))
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=32)
      (by decide) (l:=524288) (h:=567968) rfl rfl plus4Rate0xpart2 minus4Rate0xpart2
      (Fast6.endpoints reduced2 band2_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=32)
      (by decide) (l:=567968) (h:=611648) rfl rfl plus4Rate0xpart2 minus4Rate0xpart2
      (Fast6.endpoints reduced2 band2_4))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=32)
      (by decide) (l:=611648) (h:=655360) rfl rfl plus4Rate0xpart2 minus4Rate0xpart2
      (Fast6.endpoints reduced2 band2_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=32)
      (by decide) (l:=655360) (h:=699040) rfl rfl plus4Rate0xpart2 minus4Rate0xpart2
      (Fast6.endpoints reduced2 band2_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=32)
      (by decide) (l:=699040) (h:=742720) rfl rfl plus4Rate0xpart2 minus4Rate0xpart2
      (Fast6.endpoints reduced2 band2_7))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=32)
      (by decide) (l:=742720) (h:=786432) rfl rfl plus4Rate0xpart2 minus4Rate0xpart2
      (Fast6.endpoints reduced2 band2_8))))))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 393216 786432 :=
  strip2

private theorem plus4Rate0xpart3 :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0xpart3 :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced3 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1893300531 22350041670097 493000 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 64 12288 13653 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band3_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 64 13653 15018 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band3_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 64 15018 16384 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band3_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 64 16384 17749 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band3_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 64 17749 19114 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band3_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 64 19114 20480 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band3_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 64 20480 21845 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band3_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 64 21845 23210 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band3_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 64 23210 24576 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem strip3 : Bands.Band plus4 minus4 fees4 0 786432 1572864 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=64)
      (by decide) (l:=786432) (h:=873792) rfl rfl plus4Rate0xpart3 minus4Rate0xpart3
      (Fast6.endpoints reduced3 band3_0))
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=64)
      (by decide) (l:=873792) (h:=961152) rfl rfl plus4Rate0xpart3 minus4Rate0xpart3
      (Fast6.endpoints reduced3 band3_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=64)
      (by decide) (l:=961152) (h:=1048576) rfl rfl plus4Rate0xpart3 minus4Rate0xpart3
      (Fast6.endpoints reduced3 band3_2))
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=64)
      (by decide) (l:=1048576) (h:=1135936) rfl rfl plus4Rate0xpart3 minus4Rate0xpart3
      (Fast6.endpoints reduced3 band3_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=64)
      (by decide) (l:=1135936) (h:=1223296) rfl rfl plus4Rate0xpart3 minus4Rate0xpart3
      (Fast6.endpoints reduced3 band3_4))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=64)
      (by decide) (l:=1223296) (h:=1310720) rfl rfl plus4Rate0xpart3 minus4Rate0xpart3
      (Fast6.endpoints reduced3 band3_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=64)
      (by decide) (l:=1310720) (h:=1398080) rfl rfl plus4Rate0xpart3 minus4Rate0xpart3
      (Fast6.endpoints reduced3 band3_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=64)
      (by decide) (l:=1398080) (h:=1485440) rfl rfl plus4Rate0xpart3 minus4Rate0xpart3
      (Fast6.endpoints reduced3 band3_7))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=64)
      (by decide) (l:=1485440) (h:=1572864) rfl rfl plus4Rate0xpart3 minus4Rate0xpart3
      (Fast6.endpoints reduced3 band3_8))))))

theorem wide3 : Bands.Band plus4 minus4 fees4 0 786432 1572864 :=
  strip3

private theorem plus4Rate0xpart4 :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0xpart4 :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced4 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1893300531 22350041670097 493000 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 128 12288 13653 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band4_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 128 13653 15018 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band4_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 128 15018 16384 1893300531 22350041670097 33 493000 = true := by
  decide +kernel

private theorem band4_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 128 16384 17749 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band4_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 128 17749 19114 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band4_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 128 19114 20480 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band4_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 128 20480 21845 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band4_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 128 21845 23210 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem band4_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 128 23210 24576 1893300531 22350041670097 34 493000 = true := by
  decide +kernel

private theorem strip4 : Bands.Band plus4 minus4 fees4 0 1572864 3145728 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=128)
      (by decide) (l:=1572864) (h:=1747584) rfl rfl plus4Rate0xpart4 minus4Rate0xpart4
      (Fast6.endpoints reduced4 band4_0))
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=128)
      (by decide) (l:=1747584) (h:=1922304) rfl rfl plus4Rate0xpart4 minus4Rate0xpart4
      (Fast6.endpoints reduced4 band4_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=128)
      (by decide) (l:=1922304) (h:=2097152) rfl rfl plus4Rate0xpart4 minus4Rate0xpart4
      (Fast6.endpoints reduced4 band4_2))
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=128)
      (by decide) (l:=2097152) (h:=2271872) rfl rfl plus4Rate0xpart4 minus4Rate0xpart4
      (Fast6.endpoints reduced4 band4_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=128)
      (by decide) (l:=2271872) (h:=2446592) rfl rfl plus4Rate0xpart4 minus4Rate0xpart4
      (Fast6.endpoints reduced4 band4_4))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=128)
      (by decide) (l:=2446592) (h:=2621440) rfl rfl plus4Rate0xpart4 minus4Rate0xpart4
      (Fast6.endpoints reduced4 band4_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=128)
      (by decide) (l:=2621440) (h:=2796160) rfl rfl plus4Rate0xpart4 minus4Rate0xpart4
      (Fast6.endpoints reduced4 band4_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=128)
      (by decide) (l:=2796160) (h:=2970880) rfl rfl plus4Rate0xpart4 minus4Rate0xpart4
      (Fast6.endpoints reduced4 band4_7))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=128)
      (by decide) (l:=2970880) (h:=3145728) rfl rfl plus4Rate0xpart4 minus4Rate0xpart4
      (Fast6.endpoints reduced4 band4_8))))))

theorem wide4 : Bands.Band plus4 minus4 fees4 0 1572864 3145728 :=
  strip4

end Erdos699.Peaks.Eight.FourPoint.Neighbor35RankBFloor
