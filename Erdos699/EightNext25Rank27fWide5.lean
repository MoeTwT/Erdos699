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

private theorem reduced5 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 550954432 29459625035212 3600000 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 96 24576 25941 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 96 25941 27306 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band5_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 96 27306 28672 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band5_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 96 28672 30037 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band5_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 96 30037 31402 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band5_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 96 31402 32768 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 2359296 3145728 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24576) (t:=25941) (u:=96)
      (by decide) (l:=2359296) (h:=2490336) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=25941) (t:=27306) (u:=96)
      (by decide) (l:=2490336) (h:=2621376) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_1))
      (Bands.prune (j:=0) (k:=0) (s:=27306) (t:=28672) (u:=96)
      (by decide) (l:=2621376) (h:=2752512) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28672) (t:=30037) (u:=96)
      (by decide) (l:=2752512) (h:=2883552) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30037) (t:=31402) (u:=96)
      (by decide) (l:=2883552) (h:=3014592) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_4))
      (Bands.prune (j:=0) (k:=0) (s:=31402) (t:=32768) (u:=96)
      (by decide) (l:=3014592) (h:=3145728) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_5)))))

theorem wide5 : Bands.Band plus4 minus4 fees4 0 2359296 3145728 :=
  strip5

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
