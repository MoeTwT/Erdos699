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

private theorem plus4Rate142x :
    Bands.exactRates (plus4.take 142) = true := by
  decide +kernel

private theorem minus4Rate125x :
    Bands.exactRates (minus4.take 125) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 142 125)
      (Bands.reduced minus4 plus4 125 142) 1092445936 16682335076520 162027 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 142 125)
      (Bands.reduced minus4 plus4 125 142) fees4
      ((minus4.take 125).map Term.w).sum 53 2560 5120 6400 1092445936 16682335076520 30 162027 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 142 125)
      (Bands.reduced minus4 plus4 125 142) fees4
      ((minus4.take 125).map Term.w).sum 55 2560 6400 7680 1092445936 16682335076520 31 162027 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 142 125)
      (Bands.reduced minus4 plus4 125 142) fees4
      ((minus4.take 125).map Term.w).sum 55 2560 7680 8960 1092445936 16682335076520 31 162027 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 142 125)
      (Bands.reduced minus4 plus4 125 142) fees4
      ((minus4.take 125).map Term.w).sum 55 2560 8960 10240 1092445936 16682335076520 31 162027 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 13107200 26214400 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=142) (k:=125) (s:=5120) (t:=6400) (u:=2560)
      (by decide) (l:=13107200) (h:=16384000) rfl rfl plus4Rate142x minus4Rate125x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.prune (j:=142) (k:=125) (s:=6400) (t:=7680) (u:=2560)
      (by decide) (l:=16384000) (h:=19660800) rfl rfl plus4Rate142x minus4Rate125x
      (Fast6.endpoints reduced9 band9_1)))
      (Bands.join
      (Bands.prune (j:=142) (k:=125) (s:=7680) (t:=8960) (u:=2560)
      (by decide) (l:=19660800) (h:=22937600) rfl rfl plus4Rate142x minus4Rate125x
      (Fast6.endpoints reduced9 band9_2))
      (Bands.prune (j:=142) (k:=125) (s:=8960) (t:=10240) (u:=2560)
      (by decide) (l:=22937600) (h:=26214400) rfl rfl plus4Rate142x minus4Rate125x
      (Fast6.endpoints reduced9 band9_3))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 13107200 26214400 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.EqualFloor
