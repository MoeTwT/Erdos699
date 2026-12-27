module

public import Erdos699.EightP23fWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate424x :
    Bands.exactRates (plus4.take 424) = true := by
  decide +kernel

private theorem minus4Rate413x :
    Bands.exactRates (minus4.take 413) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 424 413)
      (Bands.reduced minus4 plus4 413 424) 476995560 20203783878383 1176000 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 424 413)
      (Bands.reduced minus4 plus4 413 424) fees4
      ((minus4.take 413).map Term.w).sum 59 3072 12800 14222 476995560 20203783878383 34 1176000 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 424 413)
      (Bands.reduced minus4 plus4 413 424) fees4
      ((minus4.take 413).map Term.w).sum 60 3072 14222 15644 476995560 20203783878383 35 1176000 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 424 413)
      (Bands.reduced minus4 plus4 413 424) fees4
      ((minus4.take 413).map Term.w).sum 60 3072 15644 17066 476995560 20203783878383 35 1176000 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 424 413)
      (Bands.reduced minus4 plus4 413 424) fees4
      ((minus4.take 413).map Term.w).sum 60 3072 17066 18488 476995560 20203783878383 35 1176000 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 424 413)
      (Bands.reduced minus4 plus4 413 424) fees4
      ((minus4.take 413).map Term.w).sum 60 3072 18488 19911 476995560 20203783878383 35 1176000 = true := by
  decide +kernel

private theorem band9_5 :
    Fast6.band (Bands.reduced plus4 minus4 424 413)
      (Bands.reduced minus4 plus4 413 424) fees4
      ((minus4.take 413).map Term.w).sum 60 3072 19911 21333 476995560 20203783878383 35 1176000 = true := by
  decide +kernel

private theorem band9_6 :
    Fast6.band (Bands.reduced plus4 minus4 424 413)
      (Bands.reduced minus4 plus4 413 424) fees4
      ((minus4.take 413).map Term.w).sum 61 3072 21333 22755 476995560 20203783878383 35 1176000 = true := by
  decide +kernel

private theorem band9_7 :
    Fast6.band (Bands.reduced plus4 minus4 424 413)
      (Bands.reduced minus4 plus4 413 424) fees4
      ((minus4.take 413).map Term.w).sum 61 3072 22755 24177 476995560 20203783878383 35 1176000 = true := by
  decide +kernel

private theorem band9_8 :
    Fast6.band (Bands.reduced plus4 minus4 424 413)
      (Bands.reduced minus4 plus4 413 424) fees4
      ((minus4.take 413).map Term.w).sum 61 3072 24177 25600 476995560 20203783878383 35 1176000 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 39321600 78643200 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=424) (k:=413) (s:=12800) (t:=14222) (u:=3072)
      (by decide) (l:=39321600) (h:=43689984) rfl rfl plus4Rate424x minus4Rate413x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.prune (j:=424) (k:=413) (s:=14222) (t:=15644) (u:=3072)
      (by decide) (l:=43689984) (h:=48058368) rfl rfl plus4Rate424x minus4Rate413x
      (Fast6.endpoints reduced9 band9_1)))
      (Bands.join
      (Bands.prune (j:=424) (k:=413) (s:=15644) (t:=17066) (u:=3072)
      (by decide) (l:=48058368) (h:=52426752) rfl rfl plus4Rate424x minus4Rate413x
      (Fast6.endpoints reduced9 band9_2))
      (Bands.prune (j:=424) (k:=413) (s:=17066) (t:=18488) (u:=3072)
      (by decide) (l:=52426752) (h:=56795136) rfl rfl plus4Rate424x minus4Rate413x
      (Fast6.endpoints reduced9 band9_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=424) (k:=413) (s:=18488) (t:=19911) (u:=3072)
      (by decide) (l:=56795136) (h:=61166592) rfl rfl plus4Rate424x minus4Rate413x
      (Fast6.endpoints reduced9 band9_4))
      (Bands.prune (j:=424) (k:=413) (s:=19911) (t:=21333) (u:=3072)
      (by decide) (l:=61166592) (h:=65534976) rfl rfl plus4Rate424x minus4Rate413x
      (Fast6.endpoints reduced9 band9_5)))
      (Bands.join
      (Bands.prune (j:=424) (k:=413) (s:=21333) (t:=22755) (u:=3072)
      (by decide) (l:=65534976) (h:=69903360) rfl rfl plus4Rate424x minus4Rate413x
      (Fast6.endpoints reduced9 band9_6))
      (Bands.join
      (Bands.prune (j:=424) (k:=413) (s:=22755) (t:=24177) (u:=3072)
      (by decide) (l:=69903360) (h:=74271744) rfl rfl plus4Rate424x minus4Rate413x
      (Fast6.endpoints reduced9 band9_7))
      (Bands.prune (j:=424) (k:=413) (s:=24177) (t:=25600) (u:=3072)
      (by decide) (l:=74271744) (h:=78643200) rfl rfl plus4Rate424x minus4Rate413x
      (Fast6.endpoints reduced9 band9_8))))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 39321600 78643200 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
