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

private theorem reduced4 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 550954432 29459625035212 3600000 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 96 16384 17749 550954432 29459625035212 36 3600000 = true := by
  decide +kernel

private theorem band4_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 96 17749 19114 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band4_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 96 19114 20480 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band4_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 96 20480 21845 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band4_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 96 21845 23210 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band4_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 96 23210 24576 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem strip4 : Bands.Band plus4 minus4 fees4 0 1572864 2359296 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=96)
      (by decide) (l:=1572864) (h:=1703904) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=96)
      (by decide) (l:=1703904) (h:=1834944) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_1))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=96)
      (by decide) (l:=1834944) (h:=1966080) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=96)
      (by decide) (l:=1966080) (h:=2097120) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=96)
      (by decide) (l:=2097120) (h:=2228160) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_4))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=96)
      (by decide) (l:=2228160) (h:=2359296) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_5)))))

theorem wide4 : Bands.Band plus4 minus4 fees4 0 1572864 2359296 :=
  strip4

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
