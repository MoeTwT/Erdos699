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

private theorem reduced4 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 734963328 14947012733976 1176000 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 128 24576 26021 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band4_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 128 26021 27467 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band4_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 128 27467 28912 734963328 14947012733976 35 1176000 = true := by
  decide +kernel

private theorem band4_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 128 28912 30358 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band4_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 128 30358 31804 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band4_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 31804 33249 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band4_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 33249 34695 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band4_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 34695 36141 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band4_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 36141 37586 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band4_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 37586 39032 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band4_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 39032 40478 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band4_11 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 40478 41923 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band4_12 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 41923 43369 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band4_13 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 43369 44815 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band4_14 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 44815 46260 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band4_15 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 46260 47706 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem band4_16 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 47706 49152 734963328 14947012733976 36 1176000 = true := by
  decide +kernel

private theorem strip4 : Bands.Band plus4 minus4 fees4 0 3145728 6291456 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24576) (t:=26021) (u:=128)
      (by decide) (l:=3145728) (h:=3330688) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_0))
      (Bands.prune (j:=0) (k:=0) (s:=26021) (t:=27467) (u:=128)
      (by decide) (l:=3330688) (h:=3515776) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27467) (t:=28912) (u:=128)
      (by decide) (l:=3515776) (h:=3700736) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_2))
      (Bands.prune (j:=0) (k:=0) (s:=28912) (t:=30358) (u:=128)
      (by decide) (l:=3700736) (h:=3885824) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30358) (t:=31804) (u:=128)
      (by decide) (l:=3885824) (h:=4070912) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_4))
      (Bands.prune (j:=0) (k:=0) (s:=31804) (t:=33249) (u:=128)
      (by decide) (l:=4070912) (h:=4255872) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=33249) (t:=34695) (u:=128)
      (by decide) (l:=4255872) (h:=4440960) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_6))
      (Bands.prune (j:=0) (k:=0) (s:=34695) (t:=36141) (u:=128)
      (by decide) (l:=4440960) (h:=4626048) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_7)))))
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=36141) (t:=37586) (u:=128)
      (by decide) (l:=4626048) (h:=4811008) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_8))
      (Bands.prune (j:=0) (k:=0) (s:=37586) (t:=39032) (u:=128)
      (by decide) (l:=4811008) (h:=4996096) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_9)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=39032) (t:=40478) (u:=128)
      (by decide) (l:=4996096) (h:=5181184) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_10))
      (Bands.prune (j:=0) (k:=0) (s:=40478) (t:=41923) (u:=128)
      (by decide) (l:=5181184) (h:=5366144) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_11))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=41923) (t:=43369) (u:=128)
      (by decide) (l:=5366144) (h:=5551232) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_12))
      (Bands.prune (j:=0) (k:=0) (s:=43369) (t:=44815) (u:=128)
      (by decide) (l:=5551232) (h:=5736320) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_13)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=44815) (t:=46260) (u:=128)
      (by decide) (l:=5736320) (h:=5921280) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_14))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=46260) (t:=47706) (u:=128)
      (by decide) (l:=5921280) (h:=6106368) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_15))
      (Bands.prune (j:=0) (k:=0) (s:=47706) (t:=49152) (u:=128)
      (by decide) (l:=6106368) (h:=6291456) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_16)))))))

theorem wide4 : Bands.Band plus4 minus4 fees4 0 3145728 6291456 :=
  strip4

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
