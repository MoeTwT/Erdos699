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

private theorem plus4Rate93x :
    Bands.exactRates (plus4.take 93) = true := by
  decide +kernel

private theorem minus4Rate198x :
    Bands.exactRates (minus4.take 198) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 93 198)
      (Bands.reduced minus4 plus4 198 93) 501178092 15996946091416 1176000 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 93 198)
      (Bands.reduced minus4 plus4 198 93) fees4
      ((minus4.take 198).map Term.w).sum 57 1280 7680 8960 501178092 15996946091416 34 1176000 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 93 198)
      (Bands.reduced minus4 plus4 198 93) fees4
      ((minus4.take 198).map Term.w).sum 57 1280 8960 10240 501178092 15996946091416 34 1176000 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 93 198)
      (Bands.reduced minus4 plus4 198 93) fees4
      ((minus4.take 198).map Term.w).sum 57 1280 10240 11520 501178092 15996946091416 34 1176000 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 93 198)
      (Bands.reduced minus4 plus4 198 93) fees4
      ((minus4.take 198).map Term.w).sum 57 1280 11520 12800 501178092 15996946091416 34 1176000 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 93 198)
      (Bands.reduced minus4 plus4 198 93) fees4
      ((minus4.take 198).map Term.w).sum 58 1280 12800 14080 501178092 15996946091416 34 1176000 = true := by
  decide +kernel

private theorem band9_5 :
    Fast6.band (Bands.reduced plus4 minus4 93 198)
      (Bands.reduced minus4 plus4 198 93) fees4
      ((minus4.take 198).map Term.w).sum 59 1280 14080 15360 501178092 15996946091416 35 1176000 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 9830400 19660800 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=93) (k:=198) (s:=7680) (t:=8960) (u:=1280)
      (by decide) (l:=9830400) (h:=11468800) rfl rfl plus4Rate93x minus4Rate198x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.join
      (Bands.prune (j:=93) (k:=198) (s:=8960) (t:=10240) (u:=1280)
      (by decide) (l:=11468800) (h:=13107200) rfl rfl plus4Rate93x minus4Rate198x
      (Fast6.endpoints reduced9 band9_1))
      (Bands.prune (j:=93) (k:=198) (s:=10240) (t:=11520) (u:=1280)
      (by decide) (l:=13107200) (h:=14745600) rfl rfl plus4Rate93x minus4Rate198x
      (Fast6.endpoints reduced9 band9_2))))
      (Bands.join
      (Bands.prune (j:=93) (k:=198) (s:=11520) (t:=12800) (u:=1280)
      (by decide) (l:=14745600) (h:=16384000) rfl rfl plus4Rate93x minus4Rate198x
      (Fast6.endpoints reduced9 band9_3))
      (Bands.join
      (Bands.prune (j:=93) (k:=198) (s:=12800) (t:=14080) (u:=1280)
      (by decide) (l:=16384000) (h:=18022400) rfl rfl plus4Rate93x minus4Rate198x
      (Fast6.endpoints reduced9 band9_4))
      (Bands.prune (j:=93) (k:=198) (s:=14080) (t:=15360) (u:=1280)
      (by decide) (l:=18022400) (h:=19660800) rfl rfl plus4Rate93x minus4Rate198x
      (Fast6.endpoints reduced9 band9_5)))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 9830400 19660800 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
