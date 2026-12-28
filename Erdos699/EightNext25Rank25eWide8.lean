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

private theorem plus4Rate166x :
    Bands.exactRates (plus4.take 166) = true := by
  decide +kernel

private theorem minus4Rate206x :
    Bands.exactRates (minus4.take 206) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 166 206)
      (Bands.reduced minus4 plus4 206 166) 1081974543 12741640245979 145600 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 166 206)
      (Bands.reduced minus4 plus4 206 166) fees4
      ((minus4.take 206).map Term.w).sum 53 2048 3072 4096 1081974543 12741640245979 30 145600 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 166 206)
      (Bands.reduced minus4 plus4 206 166) fees4
      ((minus4.take 206).map Term.w).sum 53 2048 4096 5120 1081974543 12741640245979 30 145600 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 166 206)
      (Bands.reduced minus4 plus4 206 166) fees4
      ((minus4.take 206).map Term.w).sum 53 2048 5120 6144 1081974543 12741640245979 30 145600 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 6291456 12582912 :=
  (Bands.join
      (Bands.prune (j:=166) (k:=206) (s:=3072) (t:=4096) (u:=2048)
      (by decide) (l:=6291456) (h:=8388608) rfl rfl plus4Rate166x minus4Rate206x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.join
      (Bands.prune (j:=166) (k:=206) (s:=4096) (t:=5120) (u:=2048)
      (by decide) (l:=8388608) (h:=10485760) rfl rfl plus4Rate166x minus4Rate206x
      (Fast6.endpoints reduced8 band8_1))
      (Bands.prune (j:=166) (k:=206) (s:=5120) (t:=6144) (u:=2048)
      (by decide) (l:=10485760) (h:=12582912) rfl rfl plus4Rate166x minus4Rate206x
      (Fast6.endpoints reduced8 band8_2))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 6291456 12582912 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25eFloor
