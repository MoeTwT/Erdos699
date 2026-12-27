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

private theorem reduced2 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1062075477 29558127334125 1176000 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 80 7680 8960 1062075477 29558127334125 34 1176000 = true := by
  decide +kernel

private theorem band2_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 80 8960 10240 1062075477 29558127334125 34 1176000 = true := by
  decide +kernel

private theorem band2_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 80 10240 11520 1062075477 29558127334125 34 1176000 = true := by
  decide +kernel

private theorem band2_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 80 11520 12800 1062075477 29558127334125 34 1176000 = true := by
  decide +kernel

private theorem band2_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 80 12800 14080 1062075477 29558127334125 34 1176000 = true := by
  decide +kernel

private theorem band2_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 80 14080 15360 1062075477 29558127334125 35 1176000 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 614400 1228800 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=7680) (t:=8960) (u:=80)
      (by decide) (l:=614400) (h:=716800) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=8960) (t:=10240) (u:=80)
      (by decide) (l:=716800) (h:=819200) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_1))
      (Bands.prune (j:=0) (k:=0) (s:=10240) (t:=11520) (u:=80)
      (by decide) (l:=819200) (h:=921600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=11520) (t:=12800) (u:=80)
      (by decide) (l:=921600) (h:=1024000) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12800) (t:=14080) (u:=80)
      (by decide) (l:=1024000) (h:=1126400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_4))
      (Bands.prune (j:=0) (k:=0) (s:=14080) (t:=15360) (u:=80)
      (by decide) (l:=1126400) (h:=1228800) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_5)))))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 614400 1228800 :=
  strip2

end Erdos699.Peaks.Eight.FourPoint.P23bFloor
