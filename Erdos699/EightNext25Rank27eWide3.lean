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

private theorem reduced3 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 734963328 14947012733976 1176000 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 64 24576 26021 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band3_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 64 26021 27467 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band3_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 64 27467 28912 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band3_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 64 28912 30358 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band3_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 64 30358 31804 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band3_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 31804 33249 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band3_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 33249 34695 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band3_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 34695 36141 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band3_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 36141 37586 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band3_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 37586 39032 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band3_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 39032 40478 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band3_11 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 40478 41923 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band3_12 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 41923 43369 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band3_13 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 43369 44815 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band3_14 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 44815 46260 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band3_15 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 46260 47706 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band3_16 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 47706 49152 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem strip3 : Bands.Band plus4 minus4 fees4 0 1572864 3145728 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24576) (t:=26021) (u:=64)
      (by decide) (l:=1572864) (h:=1665344) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_0))
      (Bands.prune (j:=0) (k:=0) (s:=26021) (t:=27467) (u:=64)
      (by decide) (l:=1665344) (h:=1757888) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27467) (t:=28912) (u:=64)
      (by decide) (l:=1757888) (h:=1850368) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_2))
      (Bands.prune (j:=0) (k:=0) (s:=28912) (t:=30358) (u:=64)
      (by decide) (l:=1850368) (h:=1942912) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30358) (t:=31804) (u:=64)
      (by decide) (l:=1942912) (h:=2035456) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_4))
      (Bands.prune (j:=0) (k:=0) (s:=31804) (t:=33249) (u:=64)
      (by decide) (l:=2035456) (h:=2127936) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=33249) (t:=34695) (u:=64)
      (by decide) (l:=2127936) (h:=2220480) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_6))
      (Bands.prune (j:=0) (k:=0) (s:=34695) (t:=36141) (u:=64)
      (by decide) (l:=2220480) (h:=2313024) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_7)))))
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=36141) (t:=37586) (u:=64)
      (by decide) (l:=2313024) (h:=2405504) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_8))
      (Bands.prune (j:=0) (k:=0) (s:=37586) (t:=39032) (u:=64)
      (by decide) (l:=2405504) (h:=2498048) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_9)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=39032) (t:=40478) (u:=64)
      (by decide) (l:=2498048) (h:=2590592) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_10))
      (Bands.prune (j:=0) (k:=0) (s:=40478) (t:=41923) (u:=64)
      (by decide) (l:=2590592) (h:=2683072) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_11))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=41923) (t:=43369) (u:=64)
      (by decide) (l:=2683072) (h:=2775616) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_12))
      (Bands.prune (j:=0) (k:=0) (s:=43369) (t:=44815) (u:=64)
      (by decide) (l:=2775616) (h:=2868160) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_13)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=44815) (t:=46260) (u:=64)
      (by decide) (l:=2868160) (h:=2960640) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_14))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=46260) (t:=47706) (u:=64)
      (by decide) (l:=2960640) (h:=3053184) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_15))
      (Bands.prune (j:=0) (k:=0) (s:=47706) (t:=49152) (u:=64)
      (by decide) (l:=3053184) (h:=3145728) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_16)))))))

theorem wide3 : Bands.Band plus4 minus4 fees4 0 1572864 3145728 :=
  strip3

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
