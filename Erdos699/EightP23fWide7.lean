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

private theorem plus4Rate18x :
    Bands.exactRates (plus4.take 18) = true := by
  decide +kernel

private theorem minus4Rate38x :
    Bands.exactRates (minus4.take 38) = true := by
  decide +kernel

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 18 38)
      (Bands.reduced minus4 plus4 38 18) 956233492 20921007924610 1176000 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 18 38)
      (Bands.reduced minus4 plus4 38 18) fees4
      ((minus4.take 38).map Term.w).sum 58 640 15360 16756 956233492 20921007924610 35 1176000 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 18 38)
      (Bands.reduced minus4 plus4 38 18) fees4
      ((minus4.take 38).map Term.w).sum 58 640 16756 18152 956233492 20921007924610 35 1176000 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 18 38)
      (Bands.reduced minus4 plus4 38 18) fees4
      ((minus4.take 38).map Term.w).sum 58 640 18152 19549 956233492 20921007924610 35 1176000 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 18 38)
      (Bands.reduced minus4 plus4 38 18) fees4
      ((minus4.take 38).map Term.w).sum 58 640 19549 20945 956233492 20921007924610 35 1176000 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 18 38)
      (Bands.reduced minus4 plus4 38 18) fees4
      ((minus4.take 38).map Term.w).sum 58 640 20945 22341 956233492 20921007924610 35 1176000 = true := by
  decide +kernel

private theorem band7_5 :
    Fast6.band (Bands.reduced plus4 minus4 18 38)
      (Bands.reduced minus4 plus4 38 18) fees4
      ((minus4.take 38).map Term.w).sum 58 640 22341 23738 956233492 20921007924610 35 1176000 = true := by
  decide +kernel

private theorem band7_6 :
    Fast6.band (Bands.reduced plus4 minus4 18 38)
      (Bands.reduced minus4 plus4 38 18) fees4
      ((minus4.take 38).map Term.w).sum 58 640 23738 25134 956233492 20921007924610 35 1176000 = true := by
  decide +kernel

private theorem band7_7 :
    Fast6.band (Bands.reduced plus4 minus4 18 38)
      (Bands.reduced minus4 plus4 38 18) fees4
      ((minus4.take 38).map Term.w).sum 59 640 25134 26530 956233492 20921007924610 35 1176000 = true := by
  decide +kernel

private theorem band7_8 :
    Fast6.band (Bands.reduced plus4 minus4 18 38)
      (Bands.reduced minus4 plus4 38 18) fees4
      ((minus4.take 38).map Term.w).sum 59 640 26530 27927 956233492 20921007924610 35 1176000 = true := by
  decide +kernel

private theorem band7_9 :
    Fast6.band (Bands.reduced plus4 minus4 18 38)
      (Bands.reduced minus4 plus4 38 18) fees4
      ((minus4.take 38).map Term.w).sum 60 640 27927 29323 956233492 20921007924610 36 1176000 = true := by
  decide +kernel

private theorem band7_10 :
    Fast6.band (Bands.reduced plus4 minus4 18 38)
      (Bands.reduced minus4 plus4 38 18) fees4
      ((minus4.take 38).map Term.w).sum 60 640 29323 30720 956233492 20921007924610 36 1176000 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 9830400 19660800 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=18) (k:=38) (s:=15360) (t:=16756) (u:=640)
      (by decide) (l:=9830400) (h:=10723840) rfl rfl plus4Rate18x minus4Rate38x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.prune (j:=18) (k:=38) (s:=16756) (t:=18152) (u:=640)
      (by decide) (l:=10723840) (h:=11617280) rfl rfl plus4Rate18x minus4Rate38x
      (Fast6.endpoints reduced7 band7_1)))
      (Bands.join
      (Bands.prune (j:=18) (k:=38) (s:=18152) (t:=19549) (u:=640)
      (by decide) (l:=11617280) (h:=12511360) rfl rfl plus4Rate18x minus4Rate38x
      (Fast6.endpoints reduced7 band7_2))
      (Bands.join
      (Bands.prune (j:=18) (k:=38) (s:=19549) (t:=20945) (u:=640)
      (by decide) (l:=12511360) (h:=13404800) rfl rfl plus4Rate18x minus4Rate38x
      (Fast6.endpoints reduced7 band7_3))
      (Bands.prune (j:=18) (k:=38) (s:=20945) (t:=22341) (u:=640)
      (by decide) (l:=13404800) (h:=14298240) rfl rfl plus4Rate18x minus4Rate38x
      (Fast6.endpoints reduced7 band7_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=18) (k:=38) (s:=22341) (t:=23738) (u:=640)
      (by decide) (l:=14298240) (h:=15192320) rfl rfl plus4Rate18x minus4Rate38x
      (Fast6.endpoints reduced7 band7_5))
      (Bands.join
      (Bands.prune (j:=18) (k:=38) (s:=23738) (t:=25134) (u:=640)
      (by decide) (l:=15192320) (h:=16085760) rfl rfl plus4Rate18x minus4Rate38x
      (Fast6.endpoints reduced7 band7_6))
      (Bands.prune (j:=18) (k:=38) (s:=25134) (t:=26530) (u:=640)
      (by decide) (l:=16085760) (h:=16979200) rfl rfl plus4Rate18x minus4Rate38x
      (Fast6.endpoints reduced7 band7_7))))
      (Bands.join
      (Bands.prune (j:=18) (k:=38) (s:=26530) (t:=27927) (u:=640)
      (by decide) (l:=16979200) (h:=17873280) rfl rfl plus4Rate18x minus4Rate38x
      (Fast6.endpoints reduced7 band7_8))
      (Bands.join
      (Bands.prune (j:=18) (k:=38) (s:=27927) (t:=29323) (u:=640)
      (by decide) (l:=17873280) (h:=18766720) rfl rfl plus4Rate18x minus4Rate38x
      (Fast6.endpoints reduced7 band7_9))
      (Bands.prune (j:=18) (k:=38) (s:=29323) (t:=30720) (u:=640)
      (by decide) (l:=18766720) (h:=19660800) rfl rfl plus4Rate18x minus4Rate38x
      (Fast6.endpoints reduced7 band7_10))))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 9830400 19660800 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
