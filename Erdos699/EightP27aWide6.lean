module

public import Erdos699.EightP27aWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27aFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate16x :
    Bands.exactRates (plus4.take 16) = true := by
  decide +kernel

private theorem minus4Rate34x :
    Bands.exactRates (minus4.take 34) = true := by
  decide +kernel

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 16 34)
      (Bands.reduced minus4 plus4 34 16) 992961563 23543459557128 1176000 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 16 34)
      (Bands.reduced minus4 plus4 34 16) fees4
      ((minus4.take 34).map Term.w).sum 56 640 10240 11702 992961563 23543459557128 34 1176000 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 16 34)
      (Bands.reduced minus4 plus4 34 16) fees4
      ((minus4.take 34).map Term.w).sum 57 640 11702 13165 992961563 23543459557128 34 1176000 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 16 34)
      (Bands.reduced minus4 plus4 34 16) fees4
      ((minus4.take 34).map Term.w).sum 58 640 13165 14628 992961563 23543459557128 35 1176000 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 16 34)
      (Bands.reduced minus4 plus4 34 16) fees4
      ((minus4.take 34).map Term.w).sum 58 640 14628 16091 992961563 23543459557128 35 1176000 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 16 34)
      (Bands.reduced minus4 plus4 34 16) fees4
      ((minus4.take 34).map Term.w).sum 58 640 16091 17554 992961563 23543459557128 35 1176000 = true := by
  decide +kernel

private theorem band6_5 :
    Fast6.band (Bands.reduced plus4 minus4 16 34)
      (Bands.reduced minus4 plus4 34 16) fees4
      ((minus4.take 34).map Term.w).sum 58 640 17554 19017 992961563 23543459557128 35 1176000 = true := by
  decide +kernel

private theorem band6_6 :
    Fast6.band (Bands.reduced plus4 minus4 16 34)
      (Bands.reduced minus4 plus4 34 16) fees4
      ((minus4.take 34).map Term.w).sum 58 640 19017 20480 992961563 23543459557128 35 1176000 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 6553600 13107200 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=16) (k:=34) (s:=10240) (t:=11702) (u:=640)
      (by decide) (l:=6553600) (h:=7489280) rfl rfl plus4Rate16x minus4Rate34x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.join
      (Bands.prune (j:=16) (k:=34) (s:=11702) (t:=13165) (u:=640)
      (by decide) (l:=7489280) (h:=8425600) rfl rfl plus4Rate16x minus4Rate34x
      (Fast6.endpoints reduced6 band6_1))
      (Bands.prune (j:=16) (k:=34) (s:=13165) (t:=14628) (u:=640)
      (by decide) (l:=8425600) (h:=9361920) rfl rfl plus4Rate16x minus4Rate34x
      (Fast6.endpoints reduced6 band6_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=16) (k:=34) (s:=14628) (t:=16091) (u:=640)
      (by decide) (l:=9361920) (h:=10298240) rfl rfl plus4Rate16x minus4Rate34x
      (Fast6.endpoints reduced6 band6_3))
      (Bands.prune (j:=16) (k:=34) (s:=16091) (t:=17554) (u:=640)
      (by decide) (l:=10298240) (h:=11234560) rfl rfl plus4Rate16x minus4Rate34x
      (Fast6.endpoints reduced6 band6_4)))
      (Bands.join
      (Bands.prune (j:=16) (k:=34) (s:=17554) (t:=19017) (u:=640)
      (by decide) (l:=11234560) (h:=12170880) rfl rfl plus4Rate16x minus4Rate34x
      (Fast6.endpoints reduced6 band6_5))
      (Bands.prune (j:=16) (k:=34) (s:=19017) (t:=20480) (u:=640)
      (by decide) (l:=12170880) (h:=13107200) rfl rfl plus4Rate16x minus4Rate34x
      (Fast6.endpoints reduced6 band6_6)))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 6553600 13107200 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.P27aFloor
