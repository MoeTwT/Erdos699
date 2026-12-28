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

private theorem reduced4 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 2437458578 13835673547021 145600 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 128 3072 4096 2437458578 13835673547021 30 145600 = true := by
  decide +kernel

private theorem band4_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 128 4096 5120 2437458578 13835673547021 30 145600 = true := by
  decide +kernel

private theorem band4_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 49 128 5120 6144 2437458578 13835673547021 30 145600 = true := by
  decide +kernel

private theorem strip4 : Bands.Band plus4 minus4 fees4 0 393216 786432 :=
  (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=3072) (t:=4096) (u:=128)
      (by decide) (l:=393216) (h:=524288) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=4096) (t:=5120) (u:=128)
      (by decide) (l:=524288) (h:=655360) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_1))
      (Bands.prune (j:=0) (k:=0) (s:=5120) (t:=6144) (u:=128)
      (by decide) (l:=655360) (h:=786432) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_2))))

theorem wide4 : Bands.Band plus4 minus4 fees4 0 393216 786432 :=
  strip4

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25eFloor
