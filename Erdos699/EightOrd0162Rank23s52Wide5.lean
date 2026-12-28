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

private theorem reduced5 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 774185878 23569893552731 2255882 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 512 15360 16756 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 512 16756 18152 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band5_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 512 18152 19549 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band5_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 512 19549 20945 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band5_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 512 20945 22341 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band5_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 512 22341 23738 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band5_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 512 23738 25134 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band5_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 512 25134 26530 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band5_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 512 26530 27927 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band5_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 512 27927 29323 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band5_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 512 29323 30720 774185878 23569893552731 37 2255882 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 7864320 15728640 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15360) (t:=16756) (u:=512)
      (by decide) (l:=7864320) (h:=8579072) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_0))
      (Bands.prune (j:=0) (k:=0) (s:=16756) (t:=18152) (u:=512)
      (by decide) (l:=8579072) (h:=9293824) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=18152) (t:=19549) (u:=512)
      (by decide) (l:=9293824) (h:=10009088) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19549) (t:=20945) (u:=512)
      (by decide) (l:=10009088) (h:=10723840) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_3))
      (Bands.prune (j:=0) (k:=0) (s:=20945) (t:=22341) (u:=512)
      (by decide) (l:=10723840) (h:=11438592) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=22341) (t:=23738) (u:=512)
      (by decide) (l:=11438592) (h:=12153856) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_5))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23738) (t:=25134) (u:=512)
      (by decide) (l:=12153856) (h:=12868608) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_6))
      (Bands.prune (j:=0) (k:=0) (s:=25134) (t:=26530) (u:=512)
      (by decide) (l:=12868608) (h:=13583360) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_7))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=26530) (t:=27927) (u:=512)
      (by decide) (l:=13583360) (h:=14298624) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_8))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27927) (t:=29323) (u:=512)
      (by decide) (l:=14298624) (h:=15013376) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_9))
      (Bands.prune (j:=0) (k:=0) (s:=29323) (t:=30720) (u:=512)
      (by decide) (l:=15013376) (h:=15728640) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_10))))))

theorem wide5 : Bands.Band plus4 minus4 fees4 0 7864320 15728640 :=
  strip5

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
