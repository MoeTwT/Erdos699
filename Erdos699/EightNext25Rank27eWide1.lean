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

private theorem reduced1 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 734963328 14947012733976 1176000 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 16 24576 26021 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band1_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 16 26021 27467 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band1_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 16 27467 28912 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band1_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 16 28912 30358 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band1_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 16 30358 31804 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band1_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 31804 33249 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band1_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 33249 34695 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band1_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 34695 36141 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band1_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 36141 37586 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band1_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 37586 39032 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band1_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 39032 40478 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band1_11 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 40478 41923 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band1_12 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 41923 43369 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band1_13 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 43369 44815 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band1_14 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 44815 46260 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band1_15 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 46260 47706 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band1_16 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 47706 49152 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem strip1 : Bands.Band plus4 minus4 fees4 0 393216 786432 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24576) (t:=26021) (u:=16)
      (by decide) (l:=393216) (h:=416336) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_0))
      (Bands.prune (j:=0) (k:=0) (s:=26021) (t:=27467) (u:=16)
      (by decide) (l:=416336) (h:=439472) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27467) (t:=28912) (u:=16)
      (by decide) (l:=439472) (h:=462592) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_2))
      (Bands.prune (j:=0) (k:=0) (s:=28912) (t:=30358) (u:=16)
      (by decide) (l:=462592) (h:=485728) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30358) (t:=31804) (u:=16)
      (by decide) (l:=485728) (h:=508864) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_4))
      (Bands.prune (j:=0) (k:=0) (s:=31804) (t:=33249) (u:=16)
      (by decide) (l:=508864) (h:=531984) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=33249) (t:=34695) (u:=16)
      (by decide) (l:=531984) (h:=555120) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_6))
      (Bands.prune (j:=0) (k:=0) (s:=34695) (t:=36141) (u:=16)
      (by decide) (l:=555120) (h:=578256) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_7)))))
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=36141) (t:=37586) (u:=16)
      (by decide) (l:=578256) (h:=601376) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_8))
      (Bands.prune (j:=0) (k:=0) (s:=37586) (t:=39032) (u:=16)
      (by decide) (l:=601376) (h:=624512) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_9)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=39032) (t:=40478) (u:=16)
      (by decide) (l:=624512) (h:=647648) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_10))
      (Bands.prune (j:=0) (k:=0) (s:=40478) (t:=41923) (u:=16)
      (by decide) (l:=647648) (h:=670768) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_11))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=41923) (t:=43369) (u:=16)
      (by decide) (l:=670768) (h:=693904) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_12))
      (Bands.prune (j:=0) (k:=0) (s:=43369) (t:=44815) (u:=16)
      (by decide) (l:=693904) (h:=717040) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_13)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=44815) (t:=46260) (u:=16)
      (by decide) (l:=717040) (h:=740160) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_14))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=46260) (t:=47706) (u:=16)
      (by decide) (l:=740160) (h:=763296) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_15))
      (Bands.prune (j:=0) (k:=0) (s:=47706) (t:=49152) (u:=16)
      (by decide) (l:=763296) (h:=786432) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_16)))))))

theorem wide1 : Bands.Band plus4 minus4 fees4 0 393216 786432 :=
  strip1

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
