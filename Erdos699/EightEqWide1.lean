module

public import Erdos699.EightEqWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.EqualFloor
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
      (Bands.reduced minus4 plus4 0 0) 2266189922 17763564664497 162027 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 47 10 8960 10240 2266189922 17763564664497 31 162027 = true := by
  decide +kernel

private theorem strip1 : Bands.Band plus4 minus4 fees4 0 89600 102400 :=
  (Bands.prune (j:=0) (k:=0) (s:=8960) (t:=10240) (u:=10)
      (by decide) (l:=89600) (h:=102400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_0))

theorem wide1 : Bands.Band plus4 minus4 fees4 0 89600 102400 :=
  strip1

end Erdos699.Peaks.Eight.FourPoint.EqualFloor
