module

public import Erdos699.EightOrd0162Rank23s5Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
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

private theorem reduced4 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 749030080 36019565295464 3600000 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 20480 21942 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band4_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 21942 23405 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band4_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 23405 24868 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band4_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 24868 26331 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band4_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 26331 27794 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band4_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 27794 29257 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band4_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 29257 30720 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band4_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 30720 32182 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band4_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 256 32182 33645 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band4_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 256 33645 35108 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band4_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 256 35108 36571 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band4_11 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 256 36571 38034 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band4_12 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 38034 39497 749030080 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem band4_13 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 39497 40960 749030080 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem strip4 : Bands.Band plus4 minus4 fees4 0 5242880 10485760 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21942) (u:=256)
      (by decide) (l:=5242880) (h:=5617152) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21942) (t:=23405) (u:=256)
      (by decide) (l:=5617152) (h:=5991680) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_1))
      (Bands.prune (j:=0) (k:=0) (s:=23405) (t:=24868) (u:=256)
      (by decide) (l:=5991680) (h:=6366208) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24868) (t:=26331) (u:=256)
      (by decide) (l:=6366208) (h:=6740736) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_3))
      (Bands.prune (j:=0) (k:=0) (s:=26331) (t:=27794) (u:=256)
      (by decide) (l:=6740736) (h:=7115264) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_4)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27794) (t:=29257) (u:=256)
      (by decide) (l:=7115264) (h:=7489792) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_5))
      (Bands.prune (j:=0) (k:=0) (s:=29257) (t:=30720) (u:=256)
      (by decide) (l:=7489792) (h:=7864320) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_6)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30720) (t:=32182) (u:=256)
      (by decide) (l:=7864320) (h:=8238592) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_7))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32182) (t:=33645) (u:=256)
      (by decide) (l:=8238592) (h:=8613120) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_8))
      (Bands.prune (j:=0) (k:=0) (s:=33645) (t:=35108) (u:=256)
      (by decide) (l:=8613120) (h:=8987648) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_9))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=35108) (t:=36571) (u:=256)
      (by decide) (l:=8987648) (h:=9362176) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_10))
      (Bands.prune (j:=0) (k:=0) (s:=36571) (t:=38034) (u:=256)
      (by decide) (l:=9362176) (h:=9736704) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_11)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=38034) (t:=39497) (u:=256)
      (by decide) (l:=9736704) (h:=10111232) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_12))
      (Bands.prune (j:=0) (k:=0) (s:=39497) (t:=40960) (u:=256)
      (by decide) (l:=10111232) (h:=10485760) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_13))))))

theorem wide4 : Bands.Band plus4 minus4 fees4 0 5242880 10485760 :=
  strip4

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
