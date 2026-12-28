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

private theorem reduced3 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 774185878 23569893552731 2255882 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 128 15360 16756 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band3_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 128 16756 18152 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band3_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 128 18152 19549 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band3_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 128 19549 20945 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band3_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 128 20945 22341 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band3_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 128 22341 23738 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band3_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 128 23738 25134 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band3_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 128 25134 26530 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band3_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 128 26530 27927 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band3_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 128 27927 29323 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band3_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 128 29323 30720 774185878 23569893552731 37 2255882 = true := by
  decide +kernel

private theorem strip3 : Bands.Band plus4 minus4 fees4 0 1966080 3932160 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15360) (t:=16756) (u:=128)
      (by decide) (l:=1966080) (h:=2144768) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_0))
      (Bands.prune (j:=0) (k:=0) (s:=16756) (t:=18152) (u:=128)
      (by decide) (l:=2144768) (h:=2323456) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=18152) (t:=19549) (u:=128)
      (by decide) (l:=2323456) (h:=2502272) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19549) (t:=20945) (u:=128)
      (by decide) (l:=2502272) (h:=2680960) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_3))
      (Bands.prune (j:=0) (k:=0) (s:=20945) (t:=22341) (u:=128)
      (by decide) (l:=2680960) (h:=2859648) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=22341) (t:=23738) (u:=128)
      (by decide) (l:=2859648) (h:=3038464) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_5))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23738) (t:=25134) (u:=128)
      (by decide) (l:=3038464) (h:=3217152) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_6))
      (Bands.prune (j:=0) (k:=0) (s:=25134) (t:=26530) (u:=128)
      (by decide) (l:=3217152) (h:=3395840) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_7))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=26530) (t:=27927) (u:=128)
      (by decide) (l:=3395840) (h:=3574656) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_8))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27927) (t:=29323) (u:=128)
      (by decide) (l:=3574656) (h:=3753344) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_9))
      (Bands.prune (j:=0) (k:=0) (s:=29323) (t:=30720) (u:=128)
      (by decide) (l:=3753344) (h:=3932160) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_10))))))

theorem wide3 : Bands.Band plus4 minus4 fees4 0 1966080 3932160 :=
  strip3

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
