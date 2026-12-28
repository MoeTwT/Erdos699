module

public import Erdos699.EightOrd0162Rank23s52Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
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
      (Bands.reduced minus4 plus4 0 0) 774185878 23569893552731 2255882 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 64 15360 16756 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band2_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 64 16756 18152 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band2_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 64 18152 19549 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band2_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 64 19549 20945 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band2_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 64 20945 22341 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band2_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 64 22341 23738 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band2_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 64 23738 25134 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band2_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 64 25134 26530 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band2_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 64 26530 27927 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band2_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 64 27927 29323 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band2_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 64 29323 30720 774185878 23569893552731 37 2255882 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 983040 1966080 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15360) (t:=16756) (u:=64)
      (by decide) (l:=983040) (h:=1072384) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_0))
      (Bands.prune (j:=0) (k:=0) (s:=16756) (t:=18152) (u:=64)
      (by decide) (l:=1072384) (h:=1161728) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=18152) (t:=19549) (u:=64)
      (by decide) (l:=1161728) (h:=1251136) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19549) (t:=20945) (u:=64)
      (by decide) (l:=1251136) (h:=1340480) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_3))
      (Bands.prune (j:=0) (k:=0) (s:=20945) (t:=22341) (u:=64)
      (by decide) (l:=1340480) (h:=1429824) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=22341) (t:=23738) (u:=64)
      (by decide) (l:=1429824) (h:=1519232) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_5))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23738) (t:=25134) (u:=64)
      (by decide) (l:=1519232) (h:=1608576) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_6))
      (Bands.prune (j:=0) (k:=0) (s:=25134) (t:=26530) (u:=64)
      (by decide) (l:=1608576) (h:=1697920) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_7))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=26530) (t:=27927) (u:=64)
      (by decide) (l:=1697920) (h:=1787328) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_8))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27927) (t:=29323) (u:=64)
      (by decide) (l:=1787328) (h:=1876672) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_9))
      (Bands.prune (j:=0) (k:=0) (s:=29323) (t:=30720) (u:=64)
      (by decide) (l:=1876672) (h:=1966080) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_10))))))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 983040 1966080 :=
  strip2

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
