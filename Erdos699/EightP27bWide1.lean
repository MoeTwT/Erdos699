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

private theorem plus4Rate0x :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced1 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 718334518 14502108001305 1171792 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 50 10 6720 7680 718334518 14502108001305 34 1171792 = true := by
  decide +kernel

private theorem strip1 : Bands.Band plus4 minus4 fees4 0 67200 76800 :=
  (Bands.prune (j:=0) (k:=0) (s:=6720) (t:=7680) (u:=10)
      (by decide) (l:=67200) (h:=76800) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_0))

theorem wide1 : Bands.Band plus4 minus4 fees4 0 67200 76800 :=
  strip1

end Erdos699.Peaks.Eight.FourPoint.P27bFloor
