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

private theorem plus4Rate23x :
    Bands.exactRates (plus4.take 23) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced11 :
    Fast6.ready (Bands.reduced plus4 minus4 23 0)
      (Bands.reduced minus4 plus4 0 23) 550954432 29379730672488 3600000 = true := by
  decide +kernel

private theorem band11_0 :
    Fast6.band (Bands.reduced plus4 minus4 23 0)
      (Bands.reduced minus4 plus4 0 23) fees4
      ((minus4.take 0).map Term.w).sum 61 768 24576 25941 550954432 29379730672488 37 3600000 = true := by
  decide +kernel

private theorem band11_1 :
    Fast6.band (Bands.reduced plus4 minus4 23 0)
      (Bands.reduced minus4 plus4 0 23) fees4
      ((minus4.take 0).map Term.w).sum 61 768 25941 27306 550954432 29379730672488 37 3600000 = true := by
  decide +kernel

private theorem band11_2 :
    Fast6.band (Bands.reduced plus4 minus4 23 0)
      (Bands.reduced minus4 plus4 0 23) fees4
      ((minus4.take 0).map Term.w).sum 61 768 27306 28672 550954432 29379730672488 37 3600000 = true := by
  decide +kernel

private theorem band11_3 :
    Fast6.band (Bands.reduced plus4 minus4 23 0)
      (Bands.reduced minus4 plus4 0 23) fees4
      ((minus4.take 0).map Term.w).sum 61 768 28672 30037 550954432 29379730672488 37 3600000 = true := by
  decide +kernel

private theorem band11_4 :
    Fast6.band (Bands.reduced plus4 minus4 23 0)
      (Bands.reduced minus4 plus4 0 23) fees4
      ((minus4.take 0).map Term.w).sum 61 768 30037 31402 550954432 29379730672488 37 3600000 = true := by
  decide +kernel

private theorem band11_5 :
    Fast6.band (Bands.reduced plus4 minus4 23 0)
      (Bands.reduced minus4 plus4 0 23) fees4
      ((minus4.take 0).map Term.w).sum 61 768 31402 32768 550954432 29379730672488 37 3600000 = true := by
  decide +kernel

private theorem strip11 : Bands.Band plus4 minus4 fees4 0 18874368 25165824 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=23) (k:=0) (s:=24576) (t:=25941) (u:=768)
      (by decide) (l:=18874368) (h:=19922688) rfl rfl plus4Rate23x minus4Rate0x
      (Fast6.endpoints reduced11 band11_0))
      (Bands.join
      (Bands.prune (j:=23) (k:=0) (s:=25941) (t:=27306) (u:=768)
      (by decide) (l:=19922688) (h:=20971008) rfl rfl plus4Rate23x minus4Rate0x
      (Fast6.endpoints reduced11 band11_1))
      (Bands.prune (j:=23) (k:=0) (s:=27306) (t:=28672) (u:=768)
      (by decide) (l:=20971008) (h:=22020096) rfl rfl plus4Rate23x minus4Rate0x
      (Fast6.endpoints reduced11 band11_2))))
      (Bands.join
      (Bands.prune (j:=23) (k:=0) (s:=28672) (t:=30037) (u:=768)
      (by decide) (l:=22020096) (h:=23068416) rfl rfl plus4Rate23x minus4Rate0x
      (Fast6.endpoints reduced11 band11_3))
      (Bands.join
      (Bands.prune (j:=23) (k:=0) (s:=30037) (t:=31402) (u:=768)
      (by decide) (l:=23068416) (h:=24116736) rfl rfl plus4Rate23x minus4Rate0x
      (Fast6.endpoints reduced11 band11_4))
      (Bands.prune (j:=23) (k:=0) (s:=31402) (t:=32768) (u:=768)
      (by decide) (l:=24116736) (h:=25165824) rfl rfl plus4Rate23x minus4Rate0x
      (Fast6.endpoints reduced11 band11_5)))))

theorem wide11 : Bands.Band plus4 minus4 fees4 0 18874368 25165824 :=
  strip11

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
