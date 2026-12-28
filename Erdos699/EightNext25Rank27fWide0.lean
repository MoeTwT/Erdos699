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

private theorem reduced0 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 550954432 29459625035212 3600000 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 24 16384 17749 550954432 29459625035212 36 3600000 = true := by
  decide +kernel

private theorem band0_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 24 17749 19114 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band0_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 24 19114 20480 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band0_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 24 20480 21845 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band0_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 24 21845 23210 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band0_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 24 23210 24576 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem strip0 : Bands.Band plus4 minus4 fees4 0 393216 589824 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=24)
      (by decide) (l:=393216) (h:=425976) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=24)
      (by decide) (l:=425976) (h:=458736) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_1))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=24)
      (by decide) (l:=458736) (h:=491520) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=24)
      (by decide) (l:=491520) (h:=524280) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=24)
      (by decide) (l:=524280) (h:=557040) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_4))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=24)
      (by decide) (l:=557040) (h:=589824) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_5)))))

theorem wide0 : Bands.Band plus4 minus4 fees4 0 393216 589824 :=
  strip0

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
