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

private theorem plus4Rate238x :
    Bands.exactRates (plus4.take 238) = true := by
  decide +kernel

private theorem minus4Rate239x :
    Bands.exactRates (minus4.take 239) = true := by
  decide +kernel

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 238 239)
      (Bands.reduced minus4 plus4 239 238) 525587369 28789793986561 1176000 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 238 239)
      (Bands.reduced minus4 plus4 239 238) fees4
      ((minus4.take 239).map Term.w).sum 57 4096 4800 6000 525587369 28789793986561 33 1176000 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 238 239)
      (Bands.reduced minus4 plus4 239 238) fees4
      ((minus4.take 239).map Term.w).sum 57 4096 6000 7200 525587369 28789793986561 33 1176000 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 238 239)
      (Bands.reduced minus4 plus4 239 238) fees4
      ((minus4.take 239).map Term.w).sum 59 4096 7200 8400 525587369 28789793986561 34 1176000 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 238 239)
      (Bands.reduced minus4 plus4 239 238) fees4
      ((minus4.take 239).map Term.w).sum 59 4096 8400 9600 525587369 28789793986561 34 1176000 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 19660800 39321600 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=238) (k:=239) (s:=4800) (t:=6000) (u:=4096)
      (by decide) (l:=19660800) (h:=24576000) rfl rfl plus4Rate238x minus4Rate239x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.prune (j:=238) (k:=239) (s:=6000) (t:=7200) (u:=4096)
      (by decide) (l:=24576000) (h:=29491200) rfl rfl plus4Rate238x minus4Rate239x
      (Fast6.endpoints reduced7 band7_1)))
      (Bands.join
      (Bands.prune (j:=238) (k:=239) (s:=7200) (t:=8400) (u:=4096)
      (by decide) (l:=29491200) (h:=34406400) rfl rfl plus4Rate238x minus4Rate239x
      (Fast6.endpoints reduced7 band7_2))
      (Bands.prune (j:=238) (k:=239) (s:=8400) (t:=9600) (u:=4096)
      (by decide) (l:=34406400) (h:=39321600) rfl rfl plus4Rate238x minus4Rate239x
      (Fast6.endpoints reduced7 band7_3))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 19660800 39321600 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.P23bFloor
