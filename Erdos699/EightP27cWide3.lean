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

private theorem reduced3 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 1310567458 28892186357591 1176000 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 96 12800 14222 1310567458 28892186357591 34 1176000 = true := by
  decide +kernel

private theorem band3_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 96 14222 15644 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band3_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 96 15644 17066 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band3_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 96 17066 18488 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band3_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 96 18488 19911 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band3_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 96 19911 21333 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band3_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 96 21333 22755 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band3_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 96 22755 24177 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem band3_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 96 24177 25600 1310567458 28892186357591 35 1176000 = true := by
  decide +kernel

private theorem strip3 : Bands.Band plus4 minus4 fees4 0 1228800 2457600 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12800) (t:=14222) (u:=96)
      (by decide) (l:=1228800) (h:=1365312) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_0))
      (Bands.prune (j:=0) (k:=0) (s:=14222) (t:=15644) (u:=96)
      (by decide) (l:=1365312) (h:=1501824) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15644) (t:=17066) (u:=96)
      (by decide) (l:=1501824) (h:=1638336) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_2))
      (Bands.prune (j:=0) (k:=0) (s:=17066) (t:=18488) (u:=96)
      (by decide) (l:=1638336) (h:=1774848) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=18488) (t:=19911) (u:=96)
      (by decide) (l:=1774848) (h:=1911456) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_4))
      (Bands.prune (j:=0) (k:=0) (s:=19911) (t:=21333) (u:=96)
      (by decide) (l:=1911456) (h:=2047968) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21333) (t:=22755) (u:=96)
      (by decide) (l:=2047968) (h:=2184480) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=22755) (t:=24177) (u:=96)
      (by decide) (l:=2184480) (h:=2320992) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_7))
      (Bands.prune (j:=0) (k:=0) (s:=24177) (t:=25600) (u:=96)
      (by decide) (l:=2320992) (h:=2457600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_8))))))

theorem wide3 : Bands.Band plus4 minus4 fees4 0 1228800 2457600 :=
  strip3

end Erdos699.Peaks.Eight.FourPoint.P27cFloor
