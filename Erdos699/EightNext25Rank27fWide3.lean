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

private theorem plus4Rate0x :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced3 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 550954432 29459625035212 3600000 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 48 24576 25941 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band3_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 48 25941 27306 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band3_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 48 27306 28672 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band3_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 48 28672 30037 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band3_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 48 30037 31402 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band3_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 48 31402 32768 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem strip3 : Bands.Band plus4 minus4 fees4 0 1179648 1572864 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24576) (t:=25941) (u:=48)
      (by decide) (l:=1179648) (h:=1245168) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=25941) (t:=27306) (u:=48)
      (by decide) (l:=1245168) (h:=1310688) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_1))
      (Bands.prune (j:=0) (k:=0) (s:=27306) (t:=28672) (u:=48)
      (by decide) (l:=1310688) (h:=1376256) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28672) (t:=30037) (u:=48)
      (by decide) (l:=1376256) (h:=1441776) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30037) (t:=31402) (u:=48)
      (by decide) (l:=1441776) (h:=1507296) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_4))
      (Bands.prune (j:=0) (k:=0) (s:=31402) (t:=32768) (u:=48)
      (by decide) (l:=1507296) (h:=1572864) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_5)))))

theorem wide3 : Bands.Band plus4 minus4 fees4 0 1179648 1572864 :=
  strip3

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
