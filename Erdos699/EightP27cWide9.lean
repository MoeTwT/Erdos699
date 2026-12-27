module

public import Erdos699.EightP27cWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27cFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate878x :
    Bands.exactRates (plus4.take 878) = true := by
  decide +kernel

private theorem minus4Rate754x :
    Bands.exactRates (minus4.take 754) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 878 754)
      (Bands.reduced minus4 plus4 754 878) 295130577 26002746662713 1176000 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 878 754)
      (Bands.reduced minus4 plus4 754 878) fees4
      ((minus4.take 754).map Term.w).sum 60 12288 6400 7680 295130577 26002746662713 34 1176000 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 878 754)
      (Bands.reduced minus4 plus4 754 878) fees4
      ((minus4.take 754).map Term.w).sum 60 12288 7680 8960 295130577 26002746662713 34 1176000 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 878 754)
      (Bands.reduced minus4 plus4 754 878) fees4
      ((minus4.take 754).map Term.w).sum 60 12288 8960 10240 295130577 26002746662713 34 1176000 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 878 754)
      (Bands.reduced minus4 plus4 754 878) fees4
      ((minus4.take 754).map Term.w).sum 61 12288 10240 11520 295130577 26002746662713 34 1176000 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 878 754)
      (Bands.reduced minus4 plus4 754 878) fees4
      ((minus4.take 754).map Term.w).sum 61 12288 11520 12800 295130577 26002746662713 34 1176000 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 78643200 157286400 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=878) (k:=754) (s:=6400) (t:=7680) (u:=12288)
      (by decide) (l:=78643200) (h:=94371840) rfl rfl plus4Rate878x minus4Rate754x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.prune (j:=878) (k:=754) (s:=7680) (t:=8960) (u:=12288)
      (by decide) (l:=94371840) (h:=110100480) rfl rfl plus4Rate878x minus4Rate754x
      (Fast6.endpoints reduced9 band9_1)))
      (Bands.join
      (Bands.prune (j:=878) (k:=754) (s:=8960) (t:=10240) (u:=12288)
      (by decide) (l:=110100480) (h:=125829120) rfl rfl plus4Rate878x minus4Rate754x
      (Fast6.endpoints reduced9 band9_2))
      (Bands.join
      (Bands.prune (j:=878) (k:=754) (s:=10240) (t:=11520) (u:=12288)
      (by decide) (l:=125829120) (h:=141557760) rfl rfl plus4Rate878x minus4Rate754x
      (Fast6.endpoints reduced9 band9_3))
      (Bands.prune (j:=878) (k:=754) (s:=11520) (t:=12800) (u:=12288)
      (by decide) (l:=141557760) (h:=157286400) rfl rfl plus4Rate878x minus4Rate754x
      (Fast6.endpoints reduced9 band9_4)))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 78643200 157286400 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.P27cFloor
