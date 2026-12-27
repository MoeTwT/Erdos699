module

public import Erdos699.EightP27dWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27dFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate541x :
    Bands.exactRates (plus4.take 541) = true := by
  decide +kernel

private theorem minus4Rate521x :
    Bands.exactRates (minus4.take 521) = true := by
  decide +kernel

private theorem reduced11 :
    Fast6.ready (Bands.reduced plus4 minus4 541 521)
      (Bands.reduced minus4 plus4 521 541) 288672659 15516386330685 1176000 = true := by
  decide +kernel

private theorem band11_0 :
    Fast6.band (Bands.reduced plus4 minus4 541 521)
      (Bands.reduced minus4 plus4 521 541) fees4
      ((minus4.take 521).map Term.w).sum 59 3840 10240 11702 288672659 15516386330685 34 1176000 = true := by
  decide +kernel

private theorem band11_1 :
    Fast6.band (Bands.reduced plus4 minus4 541 521)
      (Bands.reduced minus4 plus4 521 541) fees4
      ((minus4.take 521).map Term.w).sum 59 3840 11702 13165 288672659 15516386330685 34 1176000 = true := by
  decide +kernel

private theorem band11_2 :
    Fast6.band (Bands.reduced plus4 minus4 541 521)
      (Bands.reduced minus4 plus4 521 541) fees4
      ((minus4.take 521).map Term.w).sum 60 3840 13165 14628 288672659 15516386330685 35 1176000 = true := by
  decide +kernel

private theorem band11_3 :
    Fast6.band (Bands.reduced plus4 minus4 541 521)
      (Bands.reduced minus4 plus4 521 541) fees4
      ((minus4.take 521).map Term.w).sum 60 3840 14628 16091 288672659 15516386330685 35 1176000 = true := by
  decide +kernel

private theorem band11_4 :
    Fast6.band (Bands.reduced plus4 minus4 541 521)
      (Bands.reduced minus4 plus4 521 541) fees4
      ((minus4.take 521).map Term.w).sum 61 3840 16091 17554 288672659 15516386330685 35 1176000 = true := by
  decide +kernel

private theorem band11_5 :
    Fast6.band (Bands.reduced plus4 minus4 541 521)
      (Bands.reduced minus4 plus4 521 541) fees4
      ((minus4.take 521).map Term.w).sum 61 3840 17554 19017 288672659 15516386330685 35 1176000 = true := by
  decide +kernel

private theorem band11_6 :
    Fast6.band (Bands.reduced plus4 minus4 541 521)
      (Bands.reduced minus4 plus4 521 541) fees4
      ((minus4.take 521).map Term.w).sum 61 3840 19017 20480 288672659 15516386330685 35 1176000 = true := by
  decide +kernel

private theorem strip11 : Bands.Band plus4 minus4 fees4 0 39321600 78643200 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=541) (k:=521) (s:=10240) (t:=11702) (u:=3840)
      (by decide) (l:=39321600) (h:=44935680) rfl rfl plus4Rate541x minus4Rate521x
      (Fast6.endpoints reduced11 band11_0))
      (Bands.join
      (Bands.prune (j:=541) (k:=521) (s:=11702) (t:=13165) (u:=3840)
      (by decide) (l:=44935680) (h:=50553600) rfl rfl plus4Rate541x minus4Rate521x
      (Fast6.endpoints reduced11 band11_1))
      (Bands.prune (j:=541) (k:=521) (s:=13165) (t:=14628) (u:=3840)
      (by decide) (l:=50553600) (h:=56171520) rfl rfl plus4Rate541x minus4Rate521x
      (Fast6.endpoints reduced11 band11_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=541) (k:=521) (s:=14628) (t:=16091) (u:=3840)
      (by decide) (l:=56171520) (h:=61789440) rfl rfl plus4Rate541x minus4Rate521x
      (Fast6.endpoints reduced11 band11_3))
      (Bands.prune (j:=541) (k:=521) (s:=16091) (t:=17554) (u:=3840)
      (by decide) (l:=61789440) (h:=67407360) rfl rfl plus4Rate541x minus4Rate521x
      (Fast6.endpoints reduced11 band11_4)))
      (Bands.join
      (Bands.prune (j:=541) (k:=521) (s:=17554) (t:=19017) (u:=3840)
      (by decide) (l:=67407360) (h:=73025280) rfl rfl plus4Rate541x minus4Rate521x
      (Fast6.endpoints reduced11 band11_5))
      (Bands.prune (j:=541) (k:=521) (s:=19017) (t:=20480) (u:=3840)
      (by decide) (l:=73025280) (h:=78643200) rfl rfl plus4Rate541x minus4Rate521x
      (Fast6.endpoints reduced11 band11_6)))))

theorem wide11 : Bands.Band plus4 minus4 fees4 0 39321600 78643200 :=
  strip11

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
