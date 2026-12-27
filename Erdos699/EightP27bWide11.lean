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

private theorem plus4Rate922x :
    Bands.exactRates (plus4.take 922) = true := by
  decide +kernel

private theorem minus4Rate889x :
    Bands.exactRates (minus4.take 889) = true := by
  decide +kernel

private theorem reduced11 :
    Fast6.ready (Bands.reduced plus4 minus4 922 889)
      (Bands.reduced minus4 plus4 889 922) 153096052 13189885761482 1171792 = true := by
  decide +kernel

private theorem band11_0 :
    Fast6.band (Bands.reduced plus4 minus4 922 889)
      (Bands.reduced minus4 plus4 889 922) fees4
      ((minus4.take 889).map Term.w).sum 58 10240 3840 5120 153096052 13189885761482 33 1171792 = true := by
  decide +kernel

private theorem band11_1 :
    Fast6.band (Bands.reduced plus4 minus4 922 889)
      (Bands.reduced minus4 plus4 889 922) fees4
      ((minus4.take 889).map Term.w).sum 58 10240 5120 6400 153096052 13189885761482 33 1171792 = true := by
  decide +kernel

private theorem band11_2 :
    Fast6.band (Bands.reduced plus4 minus4 922 889)
      (Bands.reduced minus4 plus4 889 922) fees4
      ((minus4.take 889).map Term.w).sum 60 10240 6400 7680 153096052 13189885761482 34 1171792 = true := by
  decide +kernel

private theorem strip11 : Bands.Band plus4 minus4 fees4 0 39321600 78643200 :=
  (Bands.join
      (Bands.prune (j:=922) (k:=889) (s:=3840) (t:=5120) (u:=10240)
      (by decide) (l:=39321600) (h:=52428800) rfl rfl plus4Rate922x minus4Rate889x
      (Fast6.endpoints reduced11 band11_0))
      (Bands.join
      (Bands.prune (j:=922) (k:=889) (s:=5120) (t:=6400) (u:=10240)
      (by decide) (l:=52428800) (h:=65536000) rfl rfl plus4Rate922x minus4Rate889x
      (Fast6.endpoints reduced11 band11_1))
      (Bands.prune (j:=922) (k:=889) (s:=6400) (t:=7680) (u:=10240)
      (by decide) (l:=65536000) (h:=78643200) rfl rfl plus4Rate922x minus4Rate889x
      (Fast6.endpoints reduced11 band11_2))))

theorem wide11 : Bands.Band plus4 minus4 fees4 0 39321600 78643200 :=
  strip11

end Erdos699.Peaks.Eight.FourPoint.P27bFloor
