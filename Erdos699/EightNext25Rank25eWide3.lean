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

private theorem plus4Rate0x :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced3 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 2437458578 13835673547021 145600 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 48 64 3072 4096 2437458578 13835673547021 30 145600 = true := by
  decide +kernel

private theorem band3_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 48 64 4096 5120 2437458578 13835673547021 30 145600 = true := by
  decide +kernel

private theorem band3_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 48 64 5120 6144 2437458578 13835673547021 30 145600 = true := by
  decide +kernel

private theorem strip3 : Bands.Band plus4 minus4 fees4 0 196608 393216 :=
  (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=3072) (t:=4096) (u:=64)
      (by decide) (l:=196608) (h:=262144) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=4096) (t:=5120) (u:=64)
      (by decide) (l:=262144) (h:=327680) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_1))
      (Bands.prune (j:=0) (k:=0) (s:=5120) (t:=6144) (u:=64)
      (by decide) (l:=327680) (h:=393216) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_2))))

theorem wide3 : Bands.Band plus4 minus4 fees4 0 196608 393216 :=
  strip3

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25eFloor
