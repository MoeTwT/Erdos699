module

public import Erdos699.EightNext25Rank25bWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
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
      (Bands.reduced minus4 plus4 0 0) 1488638753 45119716977021 1176000 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 256 6144 7372 1488638753 45119716977021 34 1176000 = true := by
  decide +kernel

private theorem band4_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 256 7372 8601 1488638753 45119716977021 34 1176000 = true := by
  decide +kernel

private theorem band4_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 256 8601 9830 1488638753 45119716977021 34 1176000 = true := by
  decide +kernel

private theorem band4_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 256 9830 11059 1488638753 45119716977021 34 1176000 = true := by
  decide +kernel

private theorem band4_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 256 11059 12288 1488638753 45119716977021 34 1176000 = true := by
  decide +kernel

private theorem strip4 : Bands.Band plus4 minus4 fees4 0 1572864 3145728 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=6144) (t:=7372) (u:=256)
      (by decide) (l:=1572864) (h:=1887232) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_0))
      (Bands.prune (j:=0) (k:=0) (s:=7372) (t:=8601) (u:=256)
      (by decide) (l:=1887232) (h:=2201856) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=8601) (t:=9830) (u:=256)
      (by decide) (l:=2201856) (h:=2516480) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=9830) (t:=11059) (u:=256)
      (by decide) (l:=2516480) (h:=2831104) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_3))
      (Bands.prune (j:=0) (k:=0) (s:=11059) (t:=12288) (u:=256)
      (by decide) (l:=2831104) (h:=3145728) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_4)))))

theorem wide4 : Bands.Band plus4 minus4 fees4 0 1572864 3145728 :=
  strip4

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
