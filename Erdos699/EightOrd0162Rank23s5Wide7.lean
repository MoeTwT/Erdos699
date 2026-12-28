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

private theorem plus4Rate135x :
    Bands.exactRates (plus4.take 135) = true := by
  decide +kernel

private theorem minus4Rate235x :
    Bands.exactRates (minus4.take 235) = true := by
  decide +kernel

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 135 235)
      (Bands.reduced minus4 plus4 235 135) 478642883 35721060824862 3600000 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 135 235)
      (Bands.reduced minus4 plus4 235 135) fees4
      ((minus4.take 235).map Term.w).sum 62 2048 20480 21942 478642883 35721060824862 37 3600000 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 135 235)
      (Bands.reduced minus4 plus4 235 135) fees4
      ((minus4.take 235).map Term.w).sum 62 2048 21942 23405 478642883 35721060824862 37 3600000 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 135 235)
      (Bands.reduced minus4 plus4 235 135) fees4
      ((minus4.take 235).map Term.w).sum 62 2048 23405 24868 478642883 35721060824862 37 3600000 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 135 235)
      (Bands.reduced minus4 plus4 235 135) fees4
      ((minus4.take 235).map Term.w).sum 62 2048 24868 26331 478642883 35721060824862 37 3600000 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 135 235)
      (Bands.reduced minus4 plus4 235 135) fees4
      ((minus4.take 235).map Term.w).sum 62 2048 26331 27794 478642883 35721060824862 37 3600000 = true := by
  decide +kernel

private theorem band7_5 :
    Fast6.band (Bands.reduced plus4 minus4 135 235)
      (Bands.reduced minus4 plus4 235 135) fees4
      ((minus4.take 235).map Term.w).sum 62 2048 27794 29257 478642883 35721060824862 37 3600000 = true := by
  decide +kernel

private theorem band7_6 :
    Fast6.band (Bands.reduced plus4 minus4 135 235)
      (Bands.reduced minus4 plus4 235 135) fees4
      ((minus4.take 235).map Term.w).sum 62 2048 29257 30720 478642883 35721060824862 37 3600000 = true := by
  decide +kernel

private theorem band7_7 :
    Fast6.band (Bands.reduced plus4 minus4 135 235)
      (Bands.reduced minus4 plus4 235 135) fees4
      ((minus4.take 235).map Term.w).sum 62 2048 30720 32182 478642883 35721060824862 37 3600000 = true := by
  decide +kernel

private theorem band7_8 :
    Fast6.band (Bands.reduced plus4 minus4 135 235)
      (Bands.reduced minus4 plus4 235 135) fees4
      ((minus4.take 235).map Term.w).sum 63 2048 32182 33645 478642883 35721060824862 37 3600000 = true := by
  decide +kernel

private theorem band7_9 :
    Fast6.band (Bands.reduced plus4 minus4 135 235)
      (Bands.reduced minus4 plus4 235 135) fees4
      ((minus4.take 235).map Term.w).sum 63 2048 33645 35108 478642883 35721060824862 37 3600000 = true := by
  decide +kernel

private theorem band7_10 :
    Fast6.band (Bands.reduced plus4 minus4 135 235)
      (Bands.reduced minus4 plus4 235 135) fees4
      ((minus4.take 235).map Term.w).sum 63 2048 35108 36571 478642883 35721060824862 37 3600000 = true := by
  decide +kernel

private theorem band7_11 :
    Fast6.band (Bands.reduced plus4 minus4 135 235)
      (Bands.reduced minus4 plus4 235 135) fees4
      ((minus4.take 235).map Term.w).sum 63 2048 36571 38034 478642883 35721060824862 37 3600000 = true := by
  decide +kernel

private theorem band7_12 :
    Fast6.band (Bands.reduced plus4 minus4 135 235)
      (Bands.reduced minus4 plus4 235 135) fees4
      ((minus4.take 235).map Term.w).sum 64 2048 38034 39497 478642883 35721060824862 38 3600000 = true := by
  decide +kernel

private theorem band7_13 :
    Fast6.band (Bands.reduced plus4 minus4 135 235)
      (Bands.reduced minus4 plus4 235 135) fees4
      ((minus4.take 235).map Term.w).sum 64 2048 39497 40960 478642883 35721060824862 38 3600000 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 41943040 83886080 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=135) (k:=235) (s:=20480) (t:=21942) (u:=2048)
      (by decide) (l:=41943040) (h:=44937216) rfl rfl plus4Rate135x minus4Rate235x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.join
      (Bands.prune (j:=135) (k:=235) (s:=21942) (t:=23405) (u:=2048)
      (by decide) (l:=44937216) (h:=47933440) rfl rfl plus4Rate135x minus4Rate235x
      (Fast6.endpoints reduced7 band7_1))
      (Bands.prune (j:=135) (k:=235) (s:=23405) (t:=24868) (u:=2048)
      (by decide) (l:=47933440) (h:=50929664) rfl rfl plus4Rate135x minus4Rate235x
      (Fast6.endpoints reduced7 band7_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=135) (k:=235) (s:=24868) (t:=26331) (u:=2048)
      (by decide) (l:=50929664) (h:=53925888) rfl rfl plus4Rate135x minus4Rate235x
      (Fast6.endpoints reduced7 band7_3))
      (Bands.prune (j:=135) (k:=235) (s:=26331) (t:=27794) (u:=2048)
      (by decide) (l:=53925888) (h:=56922112) rfl rfl plus4Rate135x minus4Rate235x
      (Fast6.endpoints reduced7 band7_4)))
      (Bands.join
      (Bands.prune (j:=135) (k:=235) (s:=27794) (t:=29257) (u:=2048)
      (by decide) (l:=56922112) (h:=59918336) rfl rfl plus4Rate135x minus4Rate235x
      (Fast6.endpoints reduced7 band7_5))
      (Bands.prune (j:=135) (k:=235) (s:=29257) (t:=30720) (u:=2048)
      (by decide) (l:=59918336) (h:=62914560) rfl rfl plus4Rate135x minus4Rate235x
      (Fast6.endpoints reduced7 band7_6)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=135) (k:=235) (s:=30720) (t:=32182) (u:=2048)
      (by decide) (l:=62914560) (h:=65908736) rfl rfl plus4Rate135x minus4Rate235x
      (Fast6.endpoints reduced7 band7_7))
      (Bands.join
      (Bands.prune (j:=135) (k:=235) (s:=32182) (t:=33645) (u:=2048)
      (by decide) (l:=65908736) (h:=68904960) rfl rfl plus4Rate135x minus4Rate235x
      (Fast6.endpoints reduced7 band7_8))
      (Bands.prune (j:=135) (k:=235) (s:=33645) (t:=35108) (u:=2048)
      (by decide) (l:=68904960) (h:=71901184) rfl rfl plus4Rate135x minus4Rate235x
      (Fast6.endpoints reduced7 band7_9))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=135) (k:=235) (s:=35108) (t:=36571) (u:=2048)
      (by decide) (l:=71901184) (h:=74897408) rfl rfl plus4Rate135x minus4Rate235x
      (Fast6.endpoints reduced7 band7_10))
      (Bands.prune (j:=135) (k:=235) (s:=36571) (t:=38034) (u:=2048)
      (by decide) (l:=74897408) (h:=77893632) rfl rfl plus4Rate135x minus4Rate235x
      (Fast6.endpoints reduced7 band7_11)))
      (Bands.join
      (Bands.prune (j:=135) (k:=235) (s:=38034) (t:=39497) (u:=2048)
      (by decide) (l:=77893632) (h:=80889856) rfl rfl plus4Rate135x minus4Rate235x
      (Fast6.endpoints reduced7 band7_12))
      (Bands.prune (j:=135) (k:=235) (s:=39497) (t:=40960) (u:=2048)
      (by decide) (l:=80889856) (h:=83886080) rfl rfl plus4Rate135x minus4Rate235x
      (Fast6.endpoints reduced7 band7_13))))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 41943040 83886080 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
