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

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 550954432 29459625035212 3600000 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 192 16384 17749 550954432 29459625035212 36 3600000 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 192 17749 19114 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 192 19114 20480 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 192 20480 21845 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 192 21845 23210 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem band6_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 192 23210 24576 550954432 29459625035212 37 3600000 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 3145728 4718592 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=192)
      (by decide) (l:=3145728) (h:=3407808) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=192)
      (by decide) (l:=3407808) (h:=3669888) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_1))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=192)
      (by decide) (l:=3669888) (h:=3932160) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=192)
      (by decide) (l:=3932160) (h:=4194240) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=192)
      (by decide) (l:=4194240) (h:=4456320) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_4))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=192)
      (by decide) (l:=4456320) (h:=4718592) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_5)))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 3145728 4718592 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
