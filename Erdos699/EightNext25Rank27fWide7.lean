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

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 550954432 29459625035212 3600000 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 192 24576 25941 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 192 25941 27306 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 192 27306 28672 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 192 28672 30037 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 192 30037 31402 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band7_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 192 31402 32768 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 4718592 6291456 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24576) (t:=25941) (u:=192)
      (by decide) (l:=4718592) (h:=4980672) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=25941) (t:=27306) (u:=192)
      (by decide) (l:=4980672) (h:=5242752) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_1))
      (Bands.prune (j:=0) (k:=0) (s:=27306) (t:=28672) (u:=192)
      (by decide) (l:=5242752) (h:=5505024) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28672) (t:=30037) (u:=192)
      (by decide) (l:=5505024) (h:=5767104) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30037) (t:=31402) (u:=192)
      (by decide) (l:=5767104) (h:=6029184) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_4))
      (Bands.prune (j:=0) (k:=0) (s:=31402) (t:=32768) (u:=192)
      (by decide) (l:=6029184) (h:=6291456) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_5)))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 4718592 6291456 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
