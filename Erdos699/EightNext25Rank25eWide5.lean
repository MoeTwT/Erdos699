module

public import Erdos699.EightNext25Rank25eWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25eFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate4x :
    Bands.exactRates (plus4.take 4) = true := by
  decide +kernel

private theorem minus4Rate5x :
    Bands.exactRates (minus4.take 5) = true := by
  decide +kernel

private theorem reduced5 :
    Fast6.ready (Bands.reduced plus4 minus4 4 5)
      (Bands.reduced minus4 plus4 5 4) 2170314572 13735843340358 145600 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 4 5)
      (Bands.reduced minus4 plus4 5 4) fees4
      ((minus4.take 5).map Term.w).sum 50 256 3072 4096 2170314572 13735843340358 30 145600 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 4 5)
      (Bands.reduced minus4 plus4 5 4) fees4
      ((minus4.take 5).map Term.w).sum 50 256 4096 5120 2170314572 13735843340358 30 145600 = true := by
  decide +kernel

private theorem band5_2 :
    Fast6.band (Bands.reduced plus4 minus4 4 5)
      (Bands.reduced minus4 plus4 5 4) fees4
      ((minus4.take 5).map Term.w).sum 50 256 5120 6144 2170314572 13735843340358 30 145600 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 786432 1572864 :=
  (Bands.join
      (Bands.prune (j:=4) (k:=5) (s:=3072) (t:=4096) (u:=256)
      (by decide) (l:=786432) (h:=1048576) rfl rfl plus4Rate4x minus4Rate5x
      (Fast6.endpoints reduced5 band5_0))
      (Bands.join
      (Bands.prune (j:=4) (k:=5) (s:=4096) (t:=5120) (u:=256)
      (by decide) (l:=1048576) (h:=1310720) rfl rfl plus4Rate4x minus4Rate5x
      (Fast6.endpoints reduced5 band5_1))
      (Bands.prune (j:=4) (k:=5) (s:=5120) (t:=6144) (u:=256)
      (by decide) (l:=1310720) (h:=1572864) rfl rfl plus4Rate4x minus4Rate5x
      (Fast6.endpoints reduced5 band5_2))))

theorem wide5 : Bands.Band plus4 minus4 fees4 0 786432 1572864 :=
  strip5

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25eFloor
