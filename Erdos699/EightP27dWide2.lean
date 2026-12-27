module

public import Erdos699.EightP27dWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27dFloor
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
      (Bands.reduced minus4 plus4 0 0) 766415224 16182497442575 1176000 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 20 11520 12480 766415224 16182497442575 34 1176000 = true := by
  decide +kernel

private theorem band2_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 20 12480 13440 766415224 16182497442575 34 1176000 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 230400 268800 :=
  (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=11520) (t:=12480) (u:=20)
      (by decide) (l:=230400) (h:=249600) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_0))
      (Bands.prune (j:=0) (k:=0) (s:=12480) (t:=13440) (u:=20)
      (by decide) (l:=249600) (h:=268800) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_1)))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 230400 268800 :=
  strip2

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
