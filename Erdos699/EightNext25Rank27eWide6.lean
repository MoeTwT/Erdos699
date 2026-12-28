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

private theorem plus4Rate5x :
    Bands.exactRates (plus4.take 5) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) 734963328 14932596594894 1176000 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) fees4
      ((minus4.take 0).map Term.w).sum 58 512 24576 26021 734963328 14932596594894 35 1176000 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) fees4
      ((minus4.take 0).map Term.w).sum 58 512 26021 27467 734963328 14932596594894 35 1176000 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) fees4
      ((minus4.take 0).map Term.w).sum 58 512 27467 28912 734963328 14932596594894 35 1176000 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) fees4
      ((minus4.take 0).map Term.w).sum 59 512 28912 30358 734963328 14932596594894 36 1176000 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) fees4
      ((minus4.take 0).map Term.w).sum 59 512 30358 31804 734963328 14932596594894 36 1176000 = true := by
  decide +kernel

private theorem band6_5 :
    Fast6.band (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) fees4
      ((minus4.take 0).map Term.w).sum 60 512 31804 33249 734963328 14932596594894 36 1176000 = true := by
  decide +kernel

private theorem band6_6 :
    Fast6.band (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) fees4
      ((minus4.take 0).map Term.w).sum 60 512 33249 34695 734963328 14932596594894 36 1176000 = true := by
  decide +kernel

private theorem band6_7 :
    Fast6.band (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) fees4
      ((minus4.take 0).map Term.w).sum 60 512 34695 36141 734963328 14932596594894 36 1176000 = true := by
  decide +kernel

private theorem band6_8 :
    Fast6.band (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) fees4
      ((minus4.take 0).map Term.w).sum 60 512 36141 37586 734963328 14932596594894 36 1176000 = true := by
  decide +kernel

private theorem band6_9 :
    Fast6.band (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) fees4
      ((minus4.take 0).map Term.w).sum 60 512 37586 39032 734963328 14932596594894 36 1176000 = true := by
  decide +kernel

private theorem band6_10 :
    Fast6.band (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) fees4
      ((minus4.take 0).map Term.w).sum 60 512 39032 40478 734963328 14932596594894 36 1176000 = true := by
  decide +kernel

private theorem band6_11 :
    Fast6.band (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) fees4
      ((minus4.take 0).map Term.w).sum 60 512 40478 41923 734963328 14932596594894 36 1176000 = true := by
  decide +kernel

private theorem band6_12 :
    Fast6.band (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) fees4
      ((minus4.take 0).map Term.w).sum 60 512 41923 43369 734963328 14932596594894 36 1176000 = true := by
  decide +kernel

private theorem band6_13 :
    Fast6.band (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) fees4
      ((minus4.take 0).map Term.w).sum 60 512 43369 44815 734963328 14932596594894 36 1176000 = true := by
  decide +kernel

private theorem band6_14 :
    Fast6.band (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) fees4
      ((minus4.take 0).map Term.w).sum 60 512 44815 46260 734963328 14932596594894 36 1176000 = true := by
  decide +kernel

private theorem band6_15 :
    Fast6.band (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) fees4
      ((minus4.take 0).map Term.w).sum 60 512 46260 47706 734963328 14932596594894 36 1176000 = true := by
  decide +kernel

private theorem band6_16 :
    Fast6.band (Bands.reduced plus4 minus4 5 0)
      (Bands.reduced minus4 plus4 0 5) fees4
      ((minus4.take 0).map Term.w).sum 60 512 47706 49152 734963328 14932596594894 36 1176000 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 12582912 25165824 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=5) (k:=0) (s:=24576) (t:=26021) (u:=512)
      (by decide) (l:=12582912) (h:=13322752) rfl rfl plus4Rate5x minus4Rate0x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.prune (j:=5) (k:=0) (s:=26021) (t:=27467) (u:=512)
      (by decide) (l:=13322752) (h:=14063104) rfl rfl plus4Rate5x minus4Rate0x
      (Fast6.endpoints reduced6 band6_1)))
      (Bands.join
      (Bands.prune (j:=5) (k:=0) (s:=27467) (t:=28912) (u:=512)
      (by decide) (l:=14063104) (h:=14802944) rfl rfl plus4Rate5x minus4Rate0x
      (Fast6.endpoints reduced6 band6_2))
      (Bands.prune (j:=5) (k:=0) (s:=28912) (t:=30358) (u:=512)
      (by decide) (l:=14802944) (h:=15543296) rfl rfl plus4Rate5x minus4Rate0x
      (Fast6.endpoints reduced6 band6_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=5) (k:=0) (s:=30358) (t:=31804) (u:=512)
      (by decide) (l:=15543296) (h:=16283648) rfl rfl plus4Rate5x minus4Rate0x
      (Fast6.endpoints reduced6 band6_4))
      (Bands.prune (j:=5) (k:=0) (s:=31804) (t:=33249) (u:=512)
      (by decide) (l:=16283648) (h:=17023488) rfl rfl plus4Rate5x minus4Rate0x
      (Fast6.endpoints reduced6 band6_5)))
      (Bands.join
      (Bands.prune (j:=5) (k:=0) (s:=33249) (t:=34695) (u:=512)
      (by decide) (l:=17023488) (h:=17763840) rfl rfl plus4Rate5x minus4Rate0x
      (Fast6.endpoints reduced6 band6_6))
      (Bands.prune (j:=5) (k:=0) (s:=34695) (t:=36141) (u:=512)
      (by decide) (l:=17763840) (h:=18504192) rfl rfl plus4Rate5x minus4Rate0x
      (Fast6.endpoints reduced6 band6_7)))))
      (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=5) (k:=0) (s:=36141) (t:=37586) (u:=512)
      (by decide) (l:=18504192) (h:=19244032) rfl rfl plus4Rate5x minus4Rate0x
      (Fast6.endpoints reduced6 band6_8))
      (Bands.prune (j:=5) (k:=0) (s:=37586) (t:=39032) (u:=512)
      (by decide) (l:=19244032) (h:=19984384) rfl rfl plus4Rate5x minus4Rate0x
      (Fast6.endpoints reduced6 band6_9)))
      (Bands.join
      (Bands.prune (j:=5) (k:=0) (s:=39032) (t:=40478) (u:=512)
      (by decide) (l:=19984384) (h:=20724736) rfl rfl plus4Rate5x minus4Rate0x
      (Fast6.endpoints reduced6 band6_10))
      (Bands.prune (j:=5) (k:=0) (s:=40478) (t:=41923) (u:=512)
      (by decide) (l:=20724736) (h:=21464576) rfl rfl plus4Rate5x minus4Rate0x
      (Fast6.endpoints reduced6 band6_11))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=5) (k:=0) (s:=41923) (t:=43369) (u:=512)
      (by decide) (l:=21464576) (h:=22204928) rfl rfl plus4Rate5x minus4Rate0x
      (Fast6.endpoints reduced6 band6_12))
      (Bands.prune (j:=5) (k:=0) (s:=43369) (t:=44815) (u:=512)
      (by decide) (l:=22204928) (h:=22945280) rfl rfl plus4Rate5x minus4Rate0x
      (Fast6.endpoints reduced6 band6_13)))
      (Bands.join
      (Bands.prune (j:=5) (k:=0) (s:=44815) (t:=46260) (u:=512)
      (by decide) (l:=22945280) (h:=23685120) rfl rfl plus4Rate5x minus4Rate0x
      (Fast6.endpoints reduced6 band6_14))
      (Bands.join
      (Bands.prune (j:=5) (k:=0) (s:=46260) (t:=47706) (u:=512)
      (by decide) (l:=23685120) (h:=24425472) rfl rfl plus4Rate5x minus4Rate0x
      (Fast6.endpoints reduced6 band6_15))
      (Bands.prune (j:=5) (k:=0) (s:=47706) (t:=49152) (u:=512)
      (by decide) (l:=24425472) (h:=25165824) rfl rfl plus4Rate5x minus4Rate0x
      (Fast6.endpoints reduced6 band6_16)))))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 12582912 25165824 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27eFloor
