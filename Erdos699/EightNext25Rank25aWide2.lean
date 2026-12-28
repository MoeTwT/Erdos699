module

public import Erdos699.EightNext25Rank25aWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25aFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate0x :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced2 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1254840479 30213750971342 1176000 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 48 12288 13653 1254840479 30213750971342 34 1176000 = true := by
  decide +kernel

private theorem band2_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 48 13653 15018 1254840479 30213750971342 35 1176000 = true := by
  decide +kernel

private theorem band2_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 48 15018 16384 1254840479 30213750971342 35 1176000 = true := by
  decide +kernel

private theorem band2_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 48 16384 17749 1254840479 30213750971342 35 1176000 = true := by
  decide +kernel

private theorem band2_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 48 17749 19114 1254840479 30213750971342 35 1176000 = true := by
  decide +kernel

private theorem band2_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 48 19114 20480 1254840479 30213750971342 35 1176000 = true := by
  decide +kernel

private theorem band2_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 48 20480 21845 1254840479 30213750971342 35 1176000 = true := by
  decide +kernel

private theorem band2_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 48 21845 23210 1254840479 30213750971342 35 1176000 = true := by
  decide +kernel

private theorem band2_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 48 23210 24576 1254840479 30213750971342 35 1176000 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 589824 1179648 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=48)
      (by decide) (l:=589824) (h:=655344) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_0))
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=48)
      (by decide) (l:=655344) (h:=720864) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=48)
      (by decide) (l:=720864) (h:=786432) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_2))
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=48)
      (by decide) (l:=786432) (h:=851952) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=48)
      (by decide) (l:=851952) (h:=917472) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_4))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=48)
      (by decide) (l:=917472) (h:=983040) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=48)
      (by decide) (l:=983040) (h:=1048560) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=48)
      (by decide) (l:=1048560) (h:=1114080) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_7))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=48)
      (by decide) (l:=1114080) (h:=1179648) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_8))))))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 589824 1179648 :=
  strip2

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25aFloor
