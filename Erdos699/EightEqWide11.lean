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

private theorem plus4Rate947x :
    Bands.exactRates (plus4.take 947) = true := by
  decide +kernel

private theorem minus4Rate986x :
    Bands.exactRates (minus4.take 986) = true := by
  decide +kernel

private theorem reduced11 :
    Fast6.ready (Bands.reduced plus4 minus4 947 986)
      (Bands.reduced minus4 plus4 986 947) 255305052 9764434984685 162027 = true := by
  decide +kernel

private theorem band11_0 :
    Fast6.band (Bands.reduced plus4 minus4 947 986)
      (Bands.reduced minus4 plus4 986 947) fees4
      ((minus4.take 986).map Term.w).sum 56 20480 2560 3840 255305052 9764434984685 30 162027 = true := by
  decide +kernel

private theorem band11_1 :
    Fast6.band (Bands.reduced plus4 minus4 947 986)
      (Bands.reduced minus4 plus4 986 947) fees4
      ((minus4.take 986).map Term.w).sum 56 20480 3840 5120 255305052 9764434984685 30 162027 = true := by
  decide +kernel

private theorem strip11 : Bands.Band plus4 minus4 fees4 0 52428800 104857600 :=
  (Bands.join
      (Bands.prune (j:=947) (k:=986) (s:=2560) (t:=3840) (u:=20480)
      (by decide) (l:=52428800) (h:=78643200) rfl rfl plus4Rate947x minus4Rate986x
      (Fast6.endpoints reduced11 band11_0))
      (Bands.prune (j:=947) (k:=986) (s:=3840) (t:=5120) (u:=20480)
      (by decide) (l:=78643200) (h:=104857600) rfl rfl plus4Rate947x minus4Rate986x
      (Fast6.endpoints reduced11 band11_1)))

theorem wide11 : Bands.Band plus4 minus4 fees4 0 52428800 104857600 :=
  strip11

end Erdos699.Peaks.Eight.FourPoint.EqualFloor
