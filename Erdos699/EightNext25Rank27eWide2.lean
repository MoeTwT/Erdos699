module

public import Erdos699.EightNext25Rank27eWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate0x :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced2 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 734963328 14947012733976 1176000 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 32 24576 26021 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band2_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 32 26021 27467 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band2_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 32 27467 28912 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band2_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 32 28912 30358 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band2_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 32 30358 31804 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band2_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 31804 33249 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band2_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 33249 34695 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band2_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 34695 36141 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band2_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 36141 37586 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band2_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 37586 39032 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band2_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 39032 40478 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band2_11 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 40478 41923 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band2_12 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 41923 43369 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band2_13 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 43369 44815 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band2_14 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 44815 46260 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band2_15 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 46260 47706 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band2_16 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 47706 49152 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 786432 1572864 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24576) (t:=26021) (u:=32)
      (by decide) (l:=786432) (h:=832672) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_0))
      (Bands.prune (j:=0) (k:=0) (s:=26021) (t:=27467) (u:=32)
      (by decide) (l:=832672) (h:=878944) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27467) (t:=28912) (u:=32)
      (by decide) (l:=878944) (h:=925184) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_2))
      (Bands.prune (j:=0) (k:=0) (s:=28912) (t:=30358) (u:=32)
      (by decide) (l:=925184) (h:=971456) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30358) (t:=31804) (u:=32)
      (by decide) (l:=971456) (h:=1017728) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_4))
      (Bands.prune (j:=0) (k:=0) (s:=31804) (t:=33249) (u:=32)
      (by decide) (l:=1017728) (h:=1063968) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=33249) (t:=34695) (u:=32)
      (by decide) (l:=1063968) (h:=1110240) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_6))
      (Bands.prune (j:=0) (k:=0) (s:=34695) (t:=36141) (u:=32)
      (by decide) (l:=1110240) (h:=1156512) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_7)))))
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=36141) (t:=37586) (u:=32)
      (by decide) (l:=1156512) (h:=1202752) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_8))
      (Bands.prune (j:=0) (k:=0) (s:=37586) (t:=39032) (u:=32)
      (by decide) (l:=1202752) (h:=1249024) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_9)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=39032) (t:=40478) (u:=32)
      (by decide) (l:=1249024) (h:=1295296) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_10))
      (Bands.prune (j:=0) (k:=0) (s:=40478) (t:=41923) (u:=32)
      (by decide) (l:=1295296) (h:=1341536) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_11))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=41923) (t:=43369) (u:=32)
      (by decide) (l:=1341536) (h:=1387808) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_12))
      (Bands.prune (j:=0) (k:=0) (s:=43369) (t:=44815) (u:=32)
      (by decide) (l:=1387808) (h:=1434080) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_13)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=44815) (t:=46260) (u:=32)
      (by decide) (l:=1434080) (h:=1480320) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_14))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=46260) (t:=47706) (u:=32)
      (by decide) (l:=1480320) (h:=1526592) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_15))
      (Bands.prune (j:=0) (k:=0) (s:=47706) (t:=49152) (u:=32)
      (by decide) (l:=1526592) (h:=1572864) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_16)))))))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 786432 1572864 :=
  strip2

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
