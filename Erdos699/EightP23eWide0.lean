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

private theorem reduced0 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 737173638 14337424851556 1159842 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 8 24000 25200 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band0_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 8 25200 26400 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band0_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 8 26400 27600 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem band0_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 8 27600 28800 737173638 14337424851556 35 1159842 = true := by
  decide +kernel

private theorem strip0 : Bands.Band plus4 minus4 fees4 0 192000 230400 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=24000) (t:=25200) (u:=8)
      (by decide) (l:=192000) (h:=201600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_0))
      (Bands.prune (j:=0) (k:=0) (s:=25200) (t:=26400) (u:=8)
      (by decide) (l:=201600) (h:=211200) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=26400) (t:=27600) (u:=8)
      (by decide) (l:=211200) (h:=220800) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_2))
      (Bands.prune (j:=0) (k:=0) (s:=27600) (t:=28800) (u:=8)
      (by decide) (l:=220800) (h:=230400) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_3))))

theorem wide0 : Bands.Band plus4 minus4 fees4 0 192000 230400 :=
  strip0

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
