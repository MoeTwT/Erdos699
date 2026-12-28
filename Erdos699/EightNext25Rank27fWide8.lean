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

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 550954432 29459625035212 3600000 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 384 16384 17749 550954432 29459625035212 36 3600000 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 384 17749 19114 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 384 19114 20480 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 384 20480 21845 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 384 21845 23210 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band8_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 384 23210 24576 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 6291456 9437184 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=384)
      (by decide) (l:=6291456) (h:=6815616) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=384)
      (by decide) (l:=6815616) (h:=7339776) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_1))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=384)
      (by decide) (l:=7339776) (h:=7864320) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=384)
      (by decide) (l:=7864320) (h:=8388480) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=384)
      (by decide) (l:=8388480) (h:=8912640) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_4))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=384)
      (by decide) (l:=8912640) (h:=9437184) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced8 band8_5)))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 6291456 9437184 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
