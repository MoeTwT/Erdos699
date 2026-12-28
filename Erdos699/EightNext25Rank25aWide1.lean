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

private theorem reduced1 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1254840479 30213750971342 1176000 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 24 12288 13653 1254840479 30213750971342 34 1176000 = true := by
  decide +kernel

private theorem band1_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 24 13653 15018 1254840479 30213750971342 35 1176000 = true := by
  decide +kernel

private theorem band1_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 24 15018 16384 1254840479 30213750971342 35 1176000 = true := by
  decide +kernel

private theorem band1_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 24 16384 17749 1254840479 30213750971342 35 1176000 = true := by
  decide +kernel

private theorem band1_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 24 17749 19114 1254840479 30213750971342 35 1176000 = true := by
  decide +kernel

private theorem band1_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 24 19114 20480 1254840479 30213750971342 35 1176000 = true := by
  decide +kernel

private theorem band1_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 24 20480 21845 1254840479 30213750971342 35 1176000 = true := by
  decide +kernel

private theorem band1_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 24 21845 23210 1254840479 30213750971342 35 1176000 = true := by
  decide +kernel

private theorem band1_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 24 23210 24576 1254840479 30213750971342 35 1176000 = true := by
  decide +kernel

private theorem strip1 : Bands.Band plus4 minus4 fees4 0 294912 589824 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=24)
      (by decide) (l:=294912) (h:=327672) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_0))
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=24)
      (by decide) (l:=327672) (h:=360432) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=24)
      (by decide) (l:=360432) (h:=393216) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_2))
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=24)
      (by decide) (l:=393216) (h:=425976) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=24)
      (by decide) (l:=425976) (h:=458736) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_4))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=24)
      (by decide) (l:=458736) (h:=491520) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=24)
      (by decide) (l:=491520) (h:=524280) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=24)
      (by decide) (l:=524280) (h:=557040) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_7))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=24)
      (by decide) (l:=557040) (h:=589824) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_8))))))

theorem wide1 : Bands.Band plus4 minus4 fees4 0 294912 589824 :=
  strip1

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25aFloor
