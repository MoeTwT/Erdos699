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

private theorem reduced0 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 774185878 23569893552731 2255882 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 16 15360 16756 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band0_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 16 16756 18152 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band0_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 16 18152 19549 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band0_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 16 19549 20945 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band0_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 16 20945 22341 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band0_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 16 22341 23738 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band0_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 16 23738 25134 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band0_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 16 25134 26530 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band0_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 16 26530 27927 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band0_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 16 27927 29323 774185878 23569893552731 36 2255882 = true := by
  decide +kernel

private theorem band0_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 16 29323 30720 774185878 23569893552731 37 2255882 = true := by
  decide +kernel

private theorem strip0 : Bands.Band plus4 minus4 fees4 0 245760 491520 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15360) (t:=16756) (u:=16)
      (by decide) (l:=245760) (h:=268096) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_0))
      (Bands.prune (j:=0) (k:=0) (s:=16756) (t:=18152) (u:=16)
      (by decide) (l:=268096) (h:=290432) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=18152) (t:=19549) (u:=16)
      (by decide) (l:=290432) (h:=312784) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19549) (t:=20945) (u:=16)
      (by decide) (l:=312784) (h:=335120) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_3))
      (Bands.prune (j:=0) (k:=0) (s:=20945) (t:=22341) (u:=16)
      (by decide) (l:=335120) (h:=357456) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=22341) (t:=23738) (u:=16)
      (by decide) (l:=357456) (h:=379808) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_5))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23738) (t:=25134) (u:=16)
      (by decide) (l:=379808) (h:=402144) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_6))
      (Bands.prune (j:=0) (k:=0) (s:=25134) (t:=26530) (u:=16)
      (by decide) (l:=402144) (h:=424480) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_7))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=26530) (t:=27927) (u:=16)
      (by decide) (l:=424480) (h:=446832) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_8))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27927) (t:=29323) (u:=16)
      (by decide) (l:=446832) (h:=469168) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_9))
      (Bands.prune (j:=0) (k:=0) (s:=29323) (t:=30720) (u:=16)
      (by decide) (l:=469168) (h:=491520) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_10))))))

theorem wide0 : Bands.Band plus4 minus4 fees4 0 245760 491520 :=
  strip0

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s52Floor
