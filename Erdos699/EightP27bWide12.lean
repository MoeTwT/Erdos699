module

public import Erdos699.EightP27bWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate1224x :
    Bands.exactRates (plus4.take 1224) = true := by
  decide +kernel

private theorem minus4Rate1166x :
    Bands.exactRates (minus4.take 1166) = true := by
  decide +kernel

private theorem reduced12 :
    Fast6.ready (Bands.reduced plus4 minus4 1224 1166)
      (Bands.reduced minus4 plus4 1166 1224) 86392983 12230996921229 1171792 = true := by
  decide +kernel

private theorem band12_0 :
    Fast6.band (Bands.reduced plus4 minus4 1224 1166)
      (Bands.reduced minus4 plus4 1166 1224) fees4
      ((minus4.take 1166).map Term.w).sum 59 24576 3200 4266 86392983 12230996921229 33 1171792 = true := by
  decide +kernel

private theorem band12_1 :
    Fast6.band (Bands.reduced plus4 minus4 1224 1166)
      (Bands.reduced minus4 plus4 1166 1224) fees4
      ((minus4.take 1166).map Term.w).sum 59 24576 4266 5333 86392983 12230996921229 33 1171792 = true := by
  decide +kernel

private theorem band12_2 :
    Fast6.band (Bands.reduced plus4 minus4 1224 1166)
      (Bands.reduced minus4 plus4 1166 1224) fees4
      ((minus4.take 1166).map Term.w).sum 60 24576 5333 6400 86392983 12230996921229 33 1171792 = true := by
  decide +kernel

private theorem strip12 : Bands.Band plus4 minus4 fees4 0 78643200 157286400 :=
  (Bands.join
      (Bands.prune (j:=1224) (k:=1166) (s:=3200) (t:=4266) (u:=24576)
      (by decide) (l:=78643200) (h:=104841216) rfl rfl plus4Rate1224x minus4Rate1166x
      (Fast6.endpoints reduced12 band12_0))
      (Bands.join
      (Bands.prune (j:=1224) (k:=1166) (s:=4266) (t:=5333) (u:=24576)
      (by decide) (l:=104841216) (h:=131063808) rfl rfl plus4Rate1224x minus4Rate1166x
      (Fast6.endpoints reduced12 band12_1))
      (Bands.prune (j:=1224) (k:=1166) (s:=5333) (t:=6400) (u:=24576)
      (by decide) (l:=131063808) (h:=157286400) rfl rfl plus4Rate1224x minus4Rate1166x
      (Fast6.endpoints reduced12 band12_2))))

theorem wide12 : Bands.Band plus4 minus4 fees4 0 78643200 157286400 :=
  strip12

end Erdos699.Peaks.Eight.FourPoint.P27bFloor
