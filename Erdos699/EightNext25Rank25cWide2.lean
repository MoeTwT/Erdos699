module

public import Erdos699.EightNext25Rank25cWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25cFloor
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
      (Bands.reduced minus4 plus4 0 0) 1242792513 30128874079243 1176000 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 64 6144 7372 1242792513 30128874079243 34 1176000 = true := by
  decide +kernel

private theorem band2_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 64 7372 8601 1242792513 30128874079243 34 1176000 = true := by
  decide +kernel

private theorem band2_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 64 8601 9830 1242792513 30128874079243 34 1176000 = true := by
  decide +kernel

private theorem band2_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 64 9830 11059 1242792513 30128874079243 34 1176000 = true := by
  decide +kernel

private theorem band2_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 64 11059 12288 1242792513 30128874079243 34 1176000 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 393216 786432 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=6144) (t:=7372) (u:=64)
      (by decide) (l:=393216) (h:=471808) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_0))
      (Bands.prune (j:=0) (k:=0) (s:=7372) (t:=8601) (u:=64)
      (by decide) (l:=471808) (h:=550464) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=8601) (t:=9830) (u:=64)
      (by decide) (l:=550464) (h:=629120) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=9830) (t:=11059) (u:=64)
      (by decide) (l:=629120) (h:=707776) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_3))
      (Bands.prune (j:=0) (k:=0) (s:=11059) (t:=12288) (u:=64)
      (by decide) (l:=707776) (h:=786432) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_4)))))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 393216 786432 :=
  strip2

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25cFloor
