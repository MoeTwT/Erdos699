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

private theorem plus4Rate356x :
    Bands.exactRates (plus4.take 356) = true := by
  decide +kernel

private theorem minus4Rate381x :
    Bands.exactRates (minus4.take 381) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 356 381)
      (Bands.reduced minus4 plus4 381 356) 334539414 14075449647158 1171792 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 356 381)
      (Bands.reduced minus4 plus4 381 356) fees4
      ((minus4.take 381).map Term.w).sum 56 2560 3840 5120 334539414 14075449647158 33 1171792 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 356 381)
      (Bands.reduced minus4 plus4 381 356) fees4
      ((minus4.take 381).map Term.w).sum 56 2560 5120 6400 334539414 14075449647158 33 1171792 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 356 381)
      (Bands.reduced minus4 plus4 381 356) fees4
      ((minus4.take 381).map Term.w).sum 58 2560 6400 7680 334539414 14075449647158 34 1171792 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 9830400 19660800 :=
  (Bands.join
      (Bands.prune (j:=356) (k:=381) (s:=3840) (t:=5120) (u:=2560)
      (by decide) (l:=9830400) (h:=13107200) rfl rfl plus4Rate356x minus4Rate381x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.join
      (Bands.prune (j:=356) (k:=381) (s:=5120) (t:=6400) (u:=2560)
      (by decide) (l:=13107200) (h:=16384000) rfl rfl plus4Rate356x minus4Rate381x
      (Fast6.endpoints reduced9 band9_1))
      (Bands.prune (j:=356) (k:=381) (s:=6400) (t:=7680) (u:=2560)
      (by decide) (l:=16384000) (h:=19660800) rfl rfl plus4Rate356x minus4Rate381x
      (Fast6.endpoints reduced9 band9_2))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 9830400 19660800 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.P27bFloor
