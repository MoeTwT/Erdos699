module

public import Erdos699.EightP23eWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23eFloor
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

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 737173638 14337424851556 1159842 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 320 15360 16756 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 320 16756 18152 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 320 18152 19549 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 320 19549 20945 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 320 20945 22341 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band7_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 320 22341 23738 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band7_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 320 23738 25134 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band7_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 320 25134 26530 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band7_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 320 26530 27927 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band7_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 320 27927 29323 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band7_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 320 29323 30720 737173638 14337424851556 36 1159842 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 4915200 9830400 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15360) (t:=16756) (u:=320)
      (by decide) (l:=4915200) (h:=5361920) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.prune (j:=0) (k:=0) (s:=16756) (t:=18152) (u:=320)
      (by decide) (l:=5361920) (h:=5808640) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=18152) (t:=19549) (u:=320)
      (by decide) (l:=5808640) (h:=6255680) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19549) (t:=20945) (u:=320)
      (by decide) (l:=6255680) (h:=6702400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_3))
      (Bands.prune (j:=0) (k:=0) (s:=20945) (t:=22341) (u:=320)
      (by decide) (l:=6702400) (h:=7149120) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=22341) (t:=23738) (u:=320)
      (by decide) (l:=7149120) (h:=7596160) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_5))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23738) (t:=25134) (u:=320)
      (by decide) (l:=7596160) (h:=8042880) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_6))
      (Bands.prune (j:=0) (k:=0) (s:=25134) (t:=26530) (u:=320)
      (by decide) (l:=8042880) (h:=8489600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_7))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=26530) (t:=27927) (u:=320)
      (by decide) (l:=8489600) (h:=8936640) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_8))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=27927) (t:=29323) (u:=320)
      (by decide) (l:=8936640) (h:=9383360) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_9))
      (Bands.prune (j:=0) (k:=0) (s:=29323) (t:=30720) (u:=320)
      (by decide) (l:=9383360) (h:=9830400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_10))))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 4915200 9830400 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
