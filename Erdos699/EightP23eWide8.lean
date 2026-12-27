module

public import Erdos699.EightP23eWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23eFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate112x :
    Bands.exactRates (plus4.take 112) = true := by
  decide +kernel

private theorem minus4Rate183x :
    Bands.exactRates (minus4.take 183) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 112 183)
      (Bands.reduced minus4 plus4 183 112) 473457290 14138551620447 1159842 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 112 183)
      (Bands.reduced minus4 plus4 183 112) fees4
      ((minus4.take 183).map Term.w).sum 57 1280 7680 8960 473457290 14138551620447 34 1159842 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 112 183)
      (Bands.reduced minus4 plus4 183 112) fees4
      ((minus4.take 183).map Term.w).sum 57 1280 8960 10240 473457290 14138551620447 34 1159842 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 112 183)
      (Bands.reduced minus4 plus4 183 112) fees4
      ((minus4.take 183).map Term.w).sum 57 1280 10240 11520 473457290 14138551620447 34 1159842 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 112 183)
      (Bands.reduced minus4 plus4 183 112) fees4
      ((minus4.take 183).map Term.w).sum 57 1280 11520 12800 473457290 14138551620447 34 1159842 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 112 183)
      (Bands.reduced minus4 plus4 183 112) fees4
      ((minus4.take 183).map Term.w).sum 58 1280 12800 14080 473457290 14138551620447 34 1159842 = true := by
  decide +kernel

private theorem band8_5 :
    Fast6.band (Bands.reduced plus4 minus4 112 183)
      (Bands.reduced minus4 plus4 183 112) fees4
      ((minus4.take 183).map Term.w).sum 59 1280 14080 15360 473457290 14138551620447 35 1159842 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 9830400 19660800 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=112) (k:=183) (s:=7680) (t:=8960) (u:=1280)
      (by decide) (l:=9830400) (h:=11468800) rfl rfl plus4Rate112x minus4Rate183x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.join
      (Bands.prune (j:=112) (k:=183) (s:=8960) (t:=10240) (u:=1280)
      (by decide) (l:=11468800) (h:=13107200) rfl rfl plus4Rate112x minus4Rate183x
      (Fast6.endpoints reduced8 band8_1))
      (Bands.prune (j:=112) (k:=183) (s:=10240) (t:=11520) (u:=1280)
      (by decide) (l:=13107200) (h:=14745600) rfl rfl plus4Rate112x minus4Rate183x
      (Fast6.endpoints reduced8 band8_2))))
      (Bands.join
      (Bands.prune (j:=112) (k:=183) (s:=11520) (t:=12800) (u:=1280)
      (by decide) (l:=14745600) (h:=16384000) rfl rfl plus4Rate112x minus4Rate183x
      (Fast6.endpoints reduced8 band8_3))
      (Bands.join
      (Bands.prune (j:=112) (k:=183) (s:=12800) (t:=14080) (u:=1280)
      (by decide) (l:=16384000) (h:=18022400) rfl rfl plus4Rate112x minus4Rate183x
      (Fast6.endpoints reduced8 band8_4))
      (Bands.prune (j:=112) (k:=183) (s:=14080) (t:=15360) (u:=1280)
      (by decide) (l:=18022400) (h:=19660800) rfl rfl plus4Rate112x minus4Rate183x
      (Fast6.endpoints reduced8 band8_5)))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 9830400 19660800 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
