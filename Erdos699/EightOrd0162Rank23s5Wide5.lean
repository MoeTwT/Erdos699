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

private theorem reduced5 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 749030080 36019565295464 3600000 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 512 20480 21942 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 512 21942 23405 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band5_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 512 23405 24868 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band5_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 512 24868 26331 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band5_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 512 26331 27794 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band5_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 512 27794 29257 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band5_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 512 29257 30720 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band5_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 512 30720 32182 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band5_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 512 32182 33645 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band5_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 512 33645 35108 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band5_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 512 35108 36571 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band5_11 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 512 36571 38034 749030080 36019565295464 37 3600000 = true := by
  decide +kernel

private theorem band5_12 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 38034 39497 749030080 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem band5_13 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 39497 40960 749030080 36019565295464 38 3600000 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 10485760 20971520 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21942) (u:=512)
      (by decide) (l:=10485760) (h:=11234304) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21942) (t:=23405) (u:=512)
      (by decide) (l:=11234304) (h:=11983360) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_1))
      (Bands.prune (j:=0) (k:=0) (s:=23405) (t:=24868) (u:=512)
      (by decide) (l:=11983360) (h:=12732416) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24868) (t:=26331) (u:=512)
      (by decide) (l:=12732416) (h:=13481472) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_3))
      (Bands.prune (j:=0) (k:=0) (s:=26331) (t:=27794) (u:=512)
      (by decide) (l:=13481472) (h:=14230528) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_4)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27794) (t:=29257) (u:=512)
      (by decide) (l:=14230528) (h:=14979584) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_5))
      (Bands.prune (j:=0) (k:=0) (s:=29257) (t:=30720) (u:=512)
      (by decide) (l:=14979584) (h:=15728640) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_6)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=30720) (t:=32182) (u:=512)
      (by decide) (l:=15728640) (h:=16477184) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_7))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32182) (t:=33645) (u:=512)
      (by decide) (l:=16477184) (h:=17226240) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_8))
      (Bands.prune (j:=0) (k:=0) (s:=33645) (t:=35108) (u:=512)
      (by decide) (l:=17226240) (h:=17975296) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_9))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=35108) (t:=36571) (u:=512)
      (by decide) (l:=17975296) (h:=18724352) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_10))
      (Bands.prune (j:=0) (k:=0) (s:=36571) (t:=38034) (u:=512)
      (by decide) (l:=18724352) (h:=19473408) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_11)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=38034) (t:=39497) (u:=512)
      (by decide) (l:=19473408) (h:=20222464) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_12))
      (Bands.prune (j:=0) (k:=0) (s:=39497) (t:=40960) (u:=512)
      (by decide) (l:=20222464) (h:=20971520) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_13))))))

theorem wide5 : Bands.Band plus4 minus4 fees4 0 10485760 20971520 :=
  strip5

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
