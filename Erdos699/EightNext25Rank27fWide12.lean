module

public import Erdos699.EightNext25Rank27fWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate51x :
    Bands.exactRates (plus4.take 51) = true := by
  decide +kernel

private theorem minus4Rate90x :
    Bands.exactRates (minus4.take 90) = true := by
  decide +kernel

private theorem reduced12 :
    Fast6.ready (Bands.reduced plus4 minus4 51 90)
      (Bands.reduced minus4 plus4 90 51) 416933269 29320362814711 3600000 = true := by
  decide +kernel

private theorem band12_0 :
    Fast6.band (Bands.reduced plus4 minus4 51 90)
      (Bands.reduced minus4 plus4 90 51) fees4
      ((minus4.take 90).map Term.w).sum 60 1536 16384 17749 416933269 29320362814711 36 3600000 = true := by
  decide +kernel

private theorem band12_1 :
    Fast6.band (Bands.reduced plus4 minus4 51 90)
      (Bands.reduced minus4 plus4 90 51) fees4
      ((minus4.take 90).map Term.w).sum 61 1536 17749 19114 416933269 29320362814711 37 3600000 = true := by
  decide +kernel

private theorem band12_2 :
    Fast6.band (Bands.reduced plus4 minus4 51 90)
      (Bands.reduced minus4 plus4 90 51) fees4
      ((minus4.take 90).map Term.w).sum 61 1536 19114 20480 416933269 29320362814711 37 3600000 = true := by
  decide +kernel

private theorem band12_3 :
    Fast6.band (Bands.reduced plus4 minus4 51 90)
      (Bands.reduced minus4 plus4 90 51) fees4
      ((minus4.take 90).map Term.w).sum 61 1536 20480 21845 416933269 29320362814711 37 3600000 = true := by
  decide +kernel

private theorem band12_4 :
    Fast6.band (Bands.reduced plus4 minus4 51 90)
      (Bands.reduced minus4 plus4 90 51) fees4
      ((minus4.take 90).map Term.w).sum 62 1536 21845 23210 416933269 29320362814711 37 3600000 = true := by
  decide +kernel

private theorem band12_5 :
    Fast6.band (Bands.reduced plus4 minus4 51 90)
      (Bands.reduced minus4 plus4 90 51) fees4
      ((minus4.take 90).map Term.w).sum 62 1536 23210 24576 416933269 29320362814711 37 3600000 = true := by
  decide +kernel

private theorem strip12 : Bands.Band plus4 minus4 fees4 0 25165824 37748736 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=51) (k:=90) (s:=16384) (t:=17749) (u:=1536)
      (by decide) (l:=25165824) (h:=27262464) rfl rfl plus4Rate51x minus4Rate90x
      (Fast6.endpoints reduced12 band12_0))
      (Bands.join
      (Bands.prune (j:=51) (k:=90) (s:=17749) (t:=19114) (u:=1536)
      (by decide) (l:=27262464) (h:=29359104) rfl rfl plus4Rate51x minus4Rate90x
      (Fast6.endpoints reduced12 band12_1))
      (Bands.prune (j:=51) (k:=90) (s:=19114) (t:=20480) (u:=1536)
      (by decide) (l:=29359104) (h:=31457280) rfl rfl plus4Rate51x minus4Rate90x
      (Fast6.endpoints reduced12 band12_2))))
      (Bands.join
      (Bands.prune (j:=51) (k:=90) (s:=20480) (t:=21845) (u:=1536)
      (by decide) (l:=31457280) (h:=33553920) rfl rfl plus4Rate51x minus4Rate90x
      (Fast6.endpoints reduced12 band12_3))
      (Bands.join
      (Bands.prune (j:=51) (k:=90) (s:=21845) (t:=23210) (u:=1536)
      (by decide) (l:=33553920) (h:=35650560) rfl rfl plus4Rate51x minus4Rate90x
      (Fast6.endpoints reduced12 band12_4))
      (Bands.prune (j:=51) (k:=90) (s:=23210) (t:=24576) (u:=1536)
      (by decide) (l:=35650560) (h:=37748736) rfl rfl plus4Rate51x minus4Rate90x
      (Fast6.endpoints reduced12 band12_5)))))

theorem wide12 : Bands.Band plus4 minus4 fees4 0 25165824 37748736 :=
  strip12

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
