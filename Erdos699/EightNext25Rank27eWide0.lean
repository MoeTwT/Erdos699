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

private theorem reduced0 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 734963328 14947012733976 1176000 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 8 24576 26021 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band0_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 8 26021 27467 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band0_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 8 27467 28912 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band0_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 8 28912 30358 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band0_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 8 30358 31804 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band0_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 8 31804 33249 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band0_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 8 33249 34695 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band0_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 8 34695 36141 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band0_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 8 36141 37586 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band0_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 8 37586 39032 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band0_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 8 39032 40478 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band0_11 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 8 40478 41923 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band0_12 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 8 41923 43369 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band0_13 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 8 43369 44815 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band0_14 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 8 44815 46260 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band0_15 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 8 46260 47706 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band0_16 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 8 47706 49152 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem strip0 : Bands.Band plus4 minus4 fees4 0 196608 393216 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24576) (t:=26021) (u:=8)
      (by decide) (l:=196608) (h:=208168) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_0))
      (Bands.prune (j:=0) (k:=0) (s:=26021) (t:=27467) (u:=8)
      (by decide) (l:=208168) (h:=219736) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27467) (t:=28912) (u:=8)
      (by decide) (l:=219736) (h:=231296) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_2))
      (Bands.prune (j:=0) (k:=0) (s:=28912) (t:=30358) (u:=8)
      (by decide) (l:=231296) (h:=242864) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30358) (t:=31804) (u:=8)
      (by decide) (l:=242864) (h:=254432) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_4))
      (Bands.prune (j:=0) (k:=0) (s:=31804) (t:=33249) (u:=8)
      (by decide) (l:=254432) (h:=265992) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=33249) (t:=34695) (u:=8)
      (by decide) (l:=265992) (h:=277560) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_6))
      (Bands.prune (j:=0) (k:=0) (s:=34695) (t:=36141) (u:=8)
      (by decide) (l:=277560) (h:=289128) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_7)))))
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=36141) (t:=37586) (u:=8)
      (by decide) (l:=289128) (h:=300688) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_8))
      (Bands.prune (j:=0) (k:=0) (s:=37586) (t:=39032) (u:=8)
      (by decide) (l:=300688) (h:=312256) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_9)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=39032) (t:=40478) (u:=8)
      (by decide) (l:=312256) (h:=323824) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_10))
      (Bands.prune (j:=0) (k:=0) (s:=40478) (t:=41923) (u:=8)
      (by decide) (l:=323824) (h:=335384) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_11))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=41923) (t:=43369) (u:=8)
      (by decide) (l:=335384) (h:=346952) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_12))
      (Bands.prune (j:=0) (k:=0) (s:=43369) (t:=44815) (u:=8)
      (by decide) (l:=346952) (h:=358520) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_13)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=44815) (t:=46260) (u:=8)
      (by decide) (l:=358520) (h:=370080) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_14))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=46260) (t:=47706) (u:=8)
      (by decide) (l:=370080) (h:=381648) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_15))
      (Bands.prune (j:=0) (k:=0) (s:=47706) (t:=49152) (u:=8)
      (by decide) (l:=381648) (h:=393216) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_16)))))))

theorem wide0 : Bands.Band plus4 minus4 fees4 0 196608 393216 :=
  strip0

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
