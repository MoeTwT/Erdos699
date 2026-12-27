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

private theorem plus4Rate629x :
    Bands.exactRates (plus4.take 629) = true := by
  decide +kernel

private theorem minus4Rate560x :
    Bands.exactRates (minus4.take 560) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 629 560)
      (Bands.reduced minus4 plus4 560 629) 232544979 13536872496141 1159842 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 629 560)
      (Bands.reduced minus4 plus4 560 629) fees4
      ((minus4.take 560).map Term.w).sum 59 5120 7680 8960 232544979 13536872496141 34 1159842 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 629 560)
      (Bands.reduced minus4 plus4 560 629) fees4
      ((minus4.take 560).map Term.w).sum 59 5120 8960 10240 232544979 13536872496141 34 1159842 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 629 560)
      (Bands.reduced minus4 plus4 560 629) fees4
      ((minus4.take 560).map Term.w).sum 59 5120 10240 11520 232544979 13536872496141 34 1159842 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 629 560)
      (Bands.reduced minus4 plus4 560 629) fees4
      ((minus4.take 560).map Term.w).sum 59 5120 11520 12800 232544979 13536872496141 34 1159842 = true := by
  decide +kernel

private theorem band10_4 :
    Fast6.band (Bands.reduced plus4 minus4 629 560)
      (Bands.reduced minus4 plus4 560 629) fees4
      ((minus4.take 560).map Term.w).sum 60 5120 12800 14080 232544979 13536872496141 34 1159842 = true := by
  decide +kernel

private theorem band10_5 :
    Fast6.band (Bands.reduced plus4 minus4 629 560)
      (Bands.reduced minus4 plus4 560 629) fees4
      ((minus4.take 560).map Term.w).sum 61 5120 14080 15360 232544979 13536872496141 35 1159842 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 39321600 78643200 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=629) (k:=560) (s:=7680) (t:=8960) (u:=5120)
      (by decide) (l:=39321600) (h:=45875200) rfl rfl plus4Rate629x minus4Rate560x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.join
      (Bands.prune (j:=629) (k:=560) (s:=8960) (t:=10240) (u:=5120)
      (by decide) (l:=45875200) (h:=52428800) rfl rfl plus4Rate629x minus4Rate560x
      (Fast6.endpoints reduced10 band10_1))
      (Bands.prune (j:=629) (k:=560) (s:=10240) (t:=11520) (u:=5120)
      (by decide) (l:=52428800) (h:=58982400) rfl rfl plus4Rate629x minus4Rate560x
      (Fast6.endpoints reduced10 band10_2))))
      (Bands.join
      (Bands.prune (j:=629) (k:=560) (s:=11520) (t:=12800) (u:=5120)
      (by decide) (l:=58982400) (h:=65536000) rfl rfl plus4Rate629x minus4Rate560x
      (Fast6.endpoints reduced10 band10_3))
      (Bands.join
      (Bands.prune (j:=629) (k:=560) (s:=12800) (t:=14080) (u:=5120)
      (by decide) (l:=65536000) (h:=72089600) rfl rfl plus4Rate629x minus4Rate560x
      (Fast6.endpoints reduced10 band10_4))
      (Bands.prune (j:=629) (k:=560) (s:=14080) (t:=15360) (u:=5120)
      (by decide) (l:=72089600) (h:=78643200) rfl rfl plus4Rate629x minus4Rate560x
      (Fast6.endpoints reduced10 band10_5)))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 39321600 78643200 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
