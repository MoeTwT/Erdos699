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

private theorem reduced4 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 774185878 23569893552731 2255882 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 256 15360 16756 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band4_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 256 16756 18152 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band4_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 256 18152 19549 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band4_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 256 19549 20945 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band4_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 256 20945 22341 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band4_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 256 22341 23738 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band4_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 256 23738 25134 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band4_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 256 25134 26530 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band4_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 256 26530 27927 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band4_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 256 27927 29323 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band4_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 256 29323 30720 774185878 23569893552731 37 2255882 = true := by
  decide +kernel

private theorem strip4 : Bands.Band plus4 minus4 fees4 0 3932160 7864320 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15360) (t:=16756) (u:=256)
      (by decide) (l:=3932160) (h:=4289536) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_0))
      (Bands.prune (j:=0) (k:=0) (s:=16756) (t:=18152) (u:=256)
      (by decide) (l:=4289536) (h:=4646912) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=18152) (t:=19549) (u:=256)
      (by decide) (l:=4646912) (h:=5004544) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19549) (t:=20945) (u:=256)
      (by decide) (l:=5004544) (h:=5361920) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_3))
      (Bands.prune (j:=0) (k:=0) (s:=20945) (t:=22341) (u:=256)
      (by decide) (l:=5361920) (h:=5719296) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=22341) (t:=23738) (u:=256)
      (by decide) (l:=5719296) (h:=6076928) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_5))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23738) (t:=25134) (u:=256)
      (by decide) (l:=6076928) (h:=6434304) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_6))
      (Bands.prune (j:=0) (k:=0) (s:=25134) (t:=26530) (u:=256)
      (by decide) (l:=6434304) (h:=6791680) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_7))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=26530) (t:=27927) (u:=256)
      (by decide) (l:=6791680) (h:=7149312) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_8))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27927) (t:=29323) (u:=256)
      (by decide) (l:=7149312) (h:=7506688) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_9))
      (Bands.prune (j:=0) (k:=0) (s:=29323) (t:=30720) (u:=256)
      (by decide) (l:=7506688) (h:=7864320) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_10))))))

theorem wide4 : Bands.Band plus4 minus4 fees4 0 3932160 7864320 :=
  strip4

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
