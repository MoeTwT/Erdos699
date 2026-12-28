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

private theorem reduced2 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 749030080 36019565295464 3600000 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 20480 21942 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band2_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 21942 23405 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band2_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 23405 24868 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band2_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 24868 26331 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band2_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 26331 27794 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band2_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 27794 29257 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band2_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 29257 30720 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band2_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 30720 32182 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band2_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 64 32182 33645 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band2_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 64 33645 35108 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band2_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 64 35108 36571 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band2_11 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 64 36571 38034 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band2_12 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 64 38034 39497 749030080 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem band2_13 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 64 39497 40960 749030080 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 1310720 2621440 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21942) (u:=64)
      (by decide) (l:=1310720) (h:=1404288) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21942) (t:=23405) (u:=64)
      (by decide) (l:=1404288) (h:=1497920) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_1))
      (Bands.prune (j:=0) (k:=0) (s:=23405) (t:=24868) (u:=64)
      (by decide) (l:=1497920) (h:=1591552) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24868) (t:=26331) (u:=64)
      (by decide) (l:=1591552) (h:=1685184) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_3))
      (Bands.prune (j:=0) (k:=0) (s:=26331) (t:=27794) (u:=64)
      (by decide) (l:=1685184) (h:=1778816) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_4)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27794) (t:=29257) (u:=64)
      (by decide) (l:=1778816) (h:=1872448) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_5))
      (Bands.prune (j:=0) (k:=0) (s:=29257) (t:=30720) (u:=64)
      (by decide) (l:=1872448) (h:=1966080) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_6)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30720) (t:=32182) (u:=64)
      (by decide) (l:=1966080) (h:=2059648) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_7))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32182) (t:=33645) (u:=64)
      (by decide) (l:=2059648) (h:=2153280) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_8))
      (Bands.prune (j:=0) (k:=0) (s:=33645) (t:=35108) (u:=64)
      (by decide) (l:=2153280) (h:=2246912) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_9))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=35108) (t:=36571) (u:=64)
      (by decide) (l:=2246912) (h:=2340544) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_10))
      (Bands.prune (j:=0) (k:=0) (s:=36571) (t:=38034) (u:=64)
      (by decide) (l:=2340544) (h:=2434176) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_11)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=38034) (t:=39497) (u:=64)
      (by decide) (l:=2434176) (h:=2527808) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_12))
      (Bands.prune (j:=0) (k:=0) (s:=39497) (t:=40960) (u:=64)
      (by decide) (l:=2527808) (h:=2621440) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_13))))))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 1310720 2621440 :=
  strip2

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
