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

private theorem reduced1 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 749030080 36019565295464 3600000 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 20480 21942 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band1_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 21942 23405 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band1_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 23405 24868 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band1_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 24868 26331 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band1_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 26331 27794 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band1_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 27794 29257 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band1_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 29257 30720 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band1_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 32 30720 32182 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band1_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 32 32182 33645 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band1_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 32 33645 35108 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band1_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 32 35108 36571 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band1_11 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 32 36571 38034 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band1_12 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 38034 39497 749030080 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem band1_13 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 39497 40960 749030080 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem strip1 : Bands.Band plus4 minus4 fees4 0 655360 1310720 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21942) (u:=32)
      (by decide) (l:=655360) (h:=702144) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21942) (t:=23405) (u:=32)
      (by decide) (l:=702144) (h:=748960) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_1))
      (Bands.prune (j:=0) (k:=0) (s:=23405) (t:=24868) (u:=32)
      (by decide) (l:=748960) (h:=795776) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24868) (t:=26331) (u:=32)
      (by decide) (l:=795776) (h:=842592) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_3))
      (Bands.prune (j:=0) (k:=0) (s:=26331) (t:=27794) (u:=32)
      (by decide) (l:=842592) (h:=889408) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_4)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27794) (t:=29257) (u:=32)
      (by decide) (l:=889408) (h:=936224) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_5))
      (Bands.prune (j:=0) (k:=0) (s:=29257) (t:=30720) (u:=32)
      (by decide) (l:=936224) (h:=983040) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_6)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30720) (t:=32182) (u:=32)
      (by decide) (l:=983040) (h:=1029824) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_7))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32182) (t:=33645) (u:=32)
      (by decide) (l:=1029824) (h:=1076640) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_8))
      (Bands.prune (j:=0) (k:=0) (s:=33645) (t:=35108) (u:=32)
      (by decide) (l:=1076640) (h:=1123456) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_9))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=35108) (t:=36571) (u:=32)
      (by decide) (l:=1123456) (h:=1170272) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_10))
      (Bands.prune (j:=0) (k:=0) (s:=36571) (t:=38034) (u:=32)
      (by decide) (l:=1170272) (h:=1217088) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_11)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=38034) (t:=39497) (u:=32)
      (by decide) (l:=1217088) (h:=1263904) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_12))
      (Bands.prune (j:=0) (k:=0) (s:=39497) (t:=40960) (u:=32)
      (by decide) (l:=1263904) (h:=1310720) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_13))))))

theorem wide1 : Bands.Band plus4 minus4 fees4 0 655360 1310720 :=
  strip1

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
