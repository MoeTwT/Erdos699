module

public import Erdos699.EightP27bWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate543x :
    Bands.exactRates (plus4.take 543) = true := by
  decide +kernel

private theorem minus4Rate546x :
    Bands.exactRates (minus4.take 546) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 543 546)
      (Bands.reduced minus4 plus4 546 543) 257142189 13852108002387 1171792 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 543 546)
      (Bands.reduced minus4 plus4 546 543) fees4
      ((minus4.take 546).map Term.w).sum 57 4096 4800 6000 257142189 13852108002387 33 1171792 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 543 546)
      (Bands.reduced minus4 plus4 546 543) fees4
      ((minus4.take 546).map Term.w).sum 57 4096 6000 7200 257142189 13852108002387 33 1171792 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 543 546)
      (Bands.reduced minus4 plus4 546 543) fees4
      ((minus4.take 546).map Term.w).sum 59 4096 7200 8400 257142189 13852108002387 34 1171792 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 543 546)
      (Bands.reduced minus4 plus4 546 543) fees4
      ((minus4.take 546).map Term.w).sum 59 4096 8400 9600 257142189 13852108002387 34 1171792 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 19660800 39321600 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=543) (k:=546) (s:=4800) (t:=6000) (u:=4096)
      (by decide) (l:=19660800) (h:=24576000) rfl rfl plus4Rate543x minus4Rate546x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.prune (j:=543) (k:=546) (s:=6000) (t:=7200) (u:=4096)
      (by decide) (l:=24576000) (h:=29491200) rfl rfl plus4Rate543x minus4Rate546x
      (Fast6.endpoints reduced10 band10_1)))
      (Bands.join
      (Bands.prune (j:=543) (k:=546) (s:=7200) (t:=8400) (u:=4096)
      (by decide) (l:=29491200) (h:=34406400) rfl rfl plus4Rate543x minus4Rate546x
      (Fast6.endpoints reduced10 band10_2))
      (Bands.prune (j:=543) (k:=546) (s:=8400) (t:=9600) (u:=4096)
      (by decide) (l:=34406400) (h:=39321600) rfl rfl plus4Rate543x minus4Rate546x
      (Fast6.endpoints reduced10 band10_3))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 19660800 39321600 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.P27bFloor
