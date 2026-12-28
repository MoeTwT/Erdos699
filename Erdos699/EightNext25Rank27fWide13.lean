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

private theorem reduced13 :
    Fast6.ready (Bands.reduced plus4 minus4 51 90)
      (Bands.reduced minus4 plus4 90 51) 416933269 29320362814711 3600000 = true := by
  decide +kernel

private theorem band13_0 :
    Fast6.band (Bands.reduced plus4 minus4 51 90)
      (Bands.reduced minus4 plus4 90 51) fees4
      ((minus4.take 90).map Term.w).sum 62 1536 24576 25941 416933269 29320362814711 37 3600000 = true := by
  decide +kernel

private theorem band13_1 :
    Fast6.band (Bands.reduced plus4 minus4 51 90)
      (Bands.reduced minus4 plus4 90 51) fees4
      ((minus4.take 90).map Term.w).sum 62 1536 25941 27306 416933269 29320362814711 37 3600000 = true := by
  decide +kernel

private theorem band13_2 :
    Fast6.band (Bands.reduced plus4 minus4 51 90)
      (Bands.reduced minus4 plus4 90 51) fees4
      ((minus4.take 90).map Term.w).sum 62 1536 27306 28672 416933269 29320362814711 37 3600000 = true := by
  decide +kernel

private theorem band13_3 :
    Fast6.band (Bands.reduced plus4 minus4 51 90)
      (Bands.reduced minus4 plus4 90 51) fees4
      ((minus4.take 90).map Term.w).sum 62 1536 28672 30037 416933269 29320362814711 37 3600000 = true := by
  decide +kernel

private theorem band13_4 :
    Fast6.band (Bands.reduced plus4 minus4 51 90)
      (Bands.reduced minus4 plus4 90 51) fees4
      ((minus4.take 90).map Term.w).sum 62 1536 30037 31402 416933269 29320362814711 37 3600000 = true := by
  decide +kernel

private theorem band13_5 :
    Fast6.band (Bands.reduced plus4 minus4 51 90)
      (Bands.reduced minus4 plus4 90 51) fees4
      ((minus4.take 90).map Term.w).sum 62 1536 31402 32768 416933269 29320362814711 37 3600000 = true := by
  decide +kernel

private theorem strip13 : Bands.Band plus4 minus4 fees4 0 37748736 50331648 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=51) (k:=90) (s:=24576) (t:=25941) (u:=1536)
      (by decide) (l:=37748736) (h:=39845376) rfl rfl plus4Rate51x minus4Rate90x
      (Fast6.endpoints reduced13 band13_0))
      (Bands.join
      (Bands.prune (j:=51) (k:=90) (s:=25941) (t:=27306) (u:=1536)
      (by decide) (l:=39845376) (h:=41942016) rfl rfl plus4Rate51x minus4Rate90x
      (Fast6.endpoints reduced13 band13_1))
      (Bands.prune (j:=51) (k:=90) (s:=27306) (t:=28672) (u:=1536)
      (by decide) (l:=41942016) (h:=44040192) rfl rfl plus4Rate51x minus4Rate90x
      (Fast6.endpoints reduced13 band13_2))))
      (Bands.join
      (Bands.prune (j:=51) (k:=90) (s:=28672) (t:=30037) (u:=1536)
      (by decide) (l:=44040192) (h:=46136832) rfl rfl plus4Rate51x minus4Rate90x
      (Fast6.endpoints reduced13 band13_3))
      (Bands.join
      (Bands.prune (j:=51) (k:=90) (s:=30037) (t:=31402) (u:=1536)
      (by decide) (l:=46136832) (h:=48233472) rfl rfl plus4Rate51x minus4Rate90x
      (Fast6.endpoints reduced13 band13_4))
      (Bands.prune (j:=51) (k:=90) (s:=31402) (t:=32768) (u:=1536)
      (by decide) (l:=48233472) (h:=50331648) rfl rfl plus4Rate51x minus4Rate90x
      (Fast6.endpoints reduced13 band13_5)))))

theorem wide13 : Bands.Band plus4 minus4 fees4 0 37748736 50331648 :=
  strip13

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
