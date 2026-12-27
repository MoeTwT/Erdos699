module

public import Erdos699.EightP23bWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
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
      (Bands.reduced minus4 plus4 0 0) 1062075477 29558127334125 1176000 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 128 9600 10971 1062075477 29558127334125 34 1176000 = true := by
  decide +kernel

private theorem band3_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 128 10971 12342 1062075477 29558127334125 34 1176000 = true := by
  decide +kernel

private theorem band3_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 128 12342 13714 1062075477 29558127334125 34 1176000 = true := by
  decide +kernel

private theorem band3_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 128 13714 15085 1062075477 29558127334125 35 1176000 = true := by
  decide +kernel

private theorem band3_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 128 15085 16457 1062075477 29558127334125 35 1176000 = true := by
  decide +kernel

private theorem band3_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 128 16457 17828 1062075477 29558127334125 35 1176000 = true := by
  decide +kernel

private theorem band3_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 128 17828 19200 1062075477 29558127334125 35 1176000 = true := by
  decide +kernel

private theorem strip3 : Bands.Band plus4 minus4 fees4 0 1228800 2457600 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=9600) (t:=10971) (u:=128)
      (by decide) (l:=1228800) (h:=1404288) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=10971) (t:=12342) (u:=128)
      (by decide) (l:=1404288) (h:=1579776) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_1))
      (Bands.prune (j:=0) (k:=0) (s:=12342) (t:=13714) (u:=128)
      (by decide) (l:=1579776) (h:=1755392) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=13714) (t:=15085) (u:=128)
      (by decide) (l:=1755392) (h:=1930880) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_3))
      (Bands.prune (j:=0) (k:=0) (s:=15085) (t:=16457) (u:=128)
      (by decide) (l:=1930880) (h:=2106496) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_4)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=16457) (t:=17828) (u:=128)
      (by decide) (l:=2106496) (h:=2281984) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_5))
      (Bands.prune (j:=0) (k:=0) (s:=17828) (t:=19200) (u:=128)
      (by decide) (l:=2281984) (h:=2457600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_6)))))

theorem wide3 : Bands.Band plus4 minus4 fees4 0 1228800 2457600 :=
  strip3

end Erdos699.Peaks.Eight.FourPoint.P23bFloor
