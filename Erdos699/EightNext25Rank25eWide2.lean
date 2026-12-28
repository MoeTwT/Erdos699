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

private theorem reduced2 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 2437458578 13835673547021 145600 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 47 32 3072 4096 2437458578 13835673547021 30 145600 = true := by
  decide +kernel

private theorem band2_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 47 32 4096 5120 2437458578 13835673547021 30 145600 = true := by
  decide +kernel

private theorem band2_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 47 32 5120 6144 2437458578 13835673547021 30 145600 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 98304 196608 :=
  (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=3072) (t:=4096) (u:=32)
      (by decide) (l:=98304) (h:=131072) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=4096) (t:=5120) (u:=32)
      (by decide) (l:=131072) (h:=163840) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_1))
      (Bands.prune (j:=0) (k:=0) (s:=5120) (t:=6144) (u:=32)
      (by decide) (l:=163840) (h:=196608) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_2))))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 98304 196608 :=
  strip2

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25eFloor
