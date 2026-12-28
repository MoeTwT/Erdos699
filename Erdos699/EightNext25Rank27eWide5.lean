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

private theorem reduced5 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 734963328 14947012733976 1176000 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 24576 26021 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 26021 27467 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band5_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 27467 28912 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band5_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 256 28912 30358 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band5_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 256 30358 31804 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band5_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 31804 33249 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band5_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 33249 34695 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band5_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 34695 36141 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band5_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 36141 37586 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band5_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 37586 39032 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band5_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 39032 40478 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band5_11 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 40478 41923 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band5_12 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 41923 43369 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band5_13 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 43369 44815 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band5_14 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 44815 46260 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band5_15 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 46260 47706 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band5_16 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 47706 49152 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 6291456 12582912 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24576) (t:=26021) (u:=256)
      (by decide) (l:=6291456) (h:=6661376) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_0))
      (Bands.prune (j:=0) (k:=0) (s:=26021) (t:=27467) (u:=256)
      (by decide) (l:=6661376) (h:=7031552) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27467) (t:=28912) (u:=256)
      (by decide) (l:=7031552) (h:=7401472) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_2))
      (Bands.prune (j:=0) (k:=0) (s:=28912) (t:=30358) (u:=256)
      (by decide) (l:=7401472) (h:=7771648) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30358) (t:=31804) (u:=256)
      (by decide) (l:=7771648) (h:=8141824) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_4))
      (Bands.prune (j:=0) (k:=0) (s:=31804) (t:=33249) (u:=256)
      (by decide) (l:=8141824) (h:=8511744) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=33249) (t:=34695) (u:=256)
      (by decide) (l:=8511744) (h:=8881920) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_6))
      (Bands.prune (j:=0) (k:=0) (s:=34695) (t:=36141) (u:=256)
      (by decide) (l:=8881920) (h:=9252096) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_7)))))
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=36141) (t:=37586) (u:=256)
      (by decide) (l:=9252096) (h:=9622016) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_8))
      (Bands.prune (j:=0) (k:=0) (s:=37586) (t:=39032) (u:=256)
      (by decide) (l:=9622016) (h:=9992192) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_9)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=39032) (t:=40478) (u:=256)
      (by decide) (l:=9992192) (h:=10362368) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_10))
      (Bands.prune (j:=0) (k:=0) (s:=40478) (t:=41923) (u:=256)
      (by decide) (l:=10362368) (h:=10732288) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_11))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=41923) (t:=43369) (u:=256)
      (by decide) (l:=10732288) (h:=11102464) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_12))
      (Bands.prune (j:=0) (k:=0) (s:=43369) (t:=44815) (u:=256)
      (by decide) (l:=11102464) (h:=11472640) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_13)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=44815) (t:=46260) (u:=256)
      (by decide) (l:=11472640) (h:=11842560) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_14))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=46260) (t:=47706) (u:=256)
      (by decide) (l:=11842560) (h:=12212736) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_15))
      (Bands.prune (j:=0) (k:=0) (s:=47706) (t:=49152) (u:=256)
      (by decide) (l:=12212736) (h:=12582912) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_16)))))))

theorem wide5 : Bands.Band plus4 minus4 fees4 0 6291456 12582912 :=
  strip5

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
