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

private theorem reduced3 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 749030080 36019565295464 3600000 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 20480 21942 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band3_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 21942 23405 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band3_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 23405 24868 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band3_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 24868 26331 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band3_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 26331 27794 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band3_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 27794 29257 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band3_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 29257 30720 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band3_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 30720 32182 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band3_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 128 32182 33645 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band3_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 128 33645 35108 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band3_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 128 35108 36571 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band3_11 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 128 36571 38034 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band3_12 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 38034 39497 749030080 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem band3_13 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 39497 40960 749030080 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem strip3 : Bands.Band plus4 minus4 fees4 0 2621440 5242880 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21942) (u:=128)
      (by decide) (l:=2621440) (h:=2808576) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21942) (t:=23405) (u:=128)
      (by decide) (l:=2808576) (h:=2995840) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_1))
      (Bands.prune (j:=0) (k:=0) (s:=23405) (t:=24868) (u:=128)
      (by decide) (l:=2995840) (h:=3183104) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24868) (t:=26331) (u:=128)
      (by decide) (l:=3183104) (h:=3370368) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_3))
      (Bands.prune (j:=0) (k:=0) (s:=26331) (t:=27794) (u:=128)
      (by decide) (l:=3370368) (h:=3557632) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_4)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27794) (t:=29257) (u:=128)
      (by decide) (l:=3557632) (h:=3744896) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_5))
      (Bands.prune (j:=0) (k:=0) (s:=29257) (t:=30720) (u:=128)
      (by decide) (l:=3744896) (h:=3932160) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_6)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30720) (t:=32182) (u:=128)
      (by decide) (l:=3932160) (h:=4119296) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_7))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32182) (t:=33645) (u:=128)
      (by decide) (l:=4119296) (h:=4306560) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_8))
      (Bands.prune (j:=0) (k:=0) (s:=33645) (t:=35108) (u:=128)
      (by decide) (l:=4306560) (h:=4493824) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_9))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=35108) (t:=36571) (u:=128)
      (by decide) (l:=4493824) (h:=4681088) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_10))
      (Bands.prune (j:=0) (k:=0) (s:=36571) (t:=38034) (u:=128)
      (by decide) (l:=4681088) (h:=4868352) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_11)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=38034) (t:=39497) (u:=128)
      (by decide) (l:=4868352) (h:=5055616) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_12))
      (Bands.prune (j:=0) (k:=0) (s:=39497) (t:=40960) (u:=128)
      (by decide) (l:=5055616) (h:=5242880) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_13))))))

theorem wide3 : Bands.Band plus4 minus4 fees4 0 2621440 5242880 :=
  strip3

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
