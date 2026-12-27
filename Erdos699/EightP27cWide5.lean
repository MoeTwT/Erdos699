module

public import Erdos699.EightP27cWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27cFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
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
      (Bands.reduced minus4 plus4 0 0) 1310567458 28892186357591 1176000 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 384 12800 14222 1310567458 28892186357591 34 1176000 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 384 14222 15644 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band5_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 384 15644 17066 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band5_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 384 17066 18488 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band5_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 384 18488 19911 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band5_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 384 19911 21333 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band5_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 384 21333 22755 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band5_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 384 22755 24177 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band5_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 384 24177 25600 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 4915200 9830400 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12800) (t:=14222) (u:=384)
      (by decide) (l:=4915200) (h:=5461248) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_0))
      (Bands.prune (j:=0) (k:=0) (s:=14222) (t:=15644) (u:=384)
      (by decide) (l:=5461248) (h:=6007296) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15644) (t:=17066) (u:=384)
      (by decide) (l:=6007296) (h:=6553344) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_2))
      (Bands.prune (j:=0) (k:=0) (s:=17066) (t:=18488) (u:=384)
      (by decide) (l:=6553344) (h:=7099392) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=18488) (t:=19911) (u:=384)
      (by decide) (l:=7099392) (h:=7645824) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_4))
      (Bands.prune (j:=0) (k:=0) (s:=19911) (t:=21333) (u:=384)
      (by decide) (l:=7645824) (h:=8191872) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21333) (t:=22755) (u:=384)
      (by decide) (l:=8191872) (h:=8737920) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=22755) (t:=24177) (u:=384)
      (by decide) (l:=8737920) (h:=9283968) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_7))
      (Bands.prune (j:=0) (k:=0) (s:=24177) (t:=25600) (u:=384)
      (by decide) (l:=9283968) (h:=9830400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_8))))))

theorem wide5 : Bands.Band plus4 minus4 fees4 0 4915200 9830400 :=
  strip5

end Erdos699.Peaks.Eight.FourPoint.P27cFloor
