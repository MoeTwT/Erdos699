module

public import Erdos699.EightP23bWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate522x :
    Bands.exactRates (plus4.take 522) = true := by
  decide +kernel

private theorem minus4Rate466x :
    Bands.exactRates (minus4.take 466) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 522 466)
      (Bands.reduced minus4 plus4 466 522) 376269929 27820922757021 1176000 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 522 466)
      (Bands.reduced minus4 plus4 466 522) fees4
      ((minus4.take 466).map Term.w).sum 58 8192 4800 6000 376269929 27820922757021 33 1176000 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 522 466)
      (Bands.reduced minus4 plus4 466 522) fees4
      ((minus4.take 466).map Term.w).sum 58 8192 6000 7200 376269929 27820922757021 33 1176000 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 522 466)
      (Bands.reduced minus4 plus4 466 522) fees4
      ((minus4.take 466).map Term.w).sum 60 8192 7200 8400 376269929 27820922757021 34 1176000 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 522 466)
      (Bands.reduced minus4 plus4 466 522) fees4
      ((minus4.take 466).map Term.w).sum 60 8192 8400 9600 376269929 27820922757021 34 1176000 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 39321600 78643200 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=522) (k:=466) (s:=4800) (t:=6000) (u:=8192)
      (by decide) (l:=39321600) (h:=49152000) rfl rfl plus4Rate522x minus4Rate466x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.prune (j:=522) (k:=466) (s:=6000) (t:=7200) (u:=8192)
      (by decide) (l:=49152000) (h:=58982400) rfl rfl plus4Rate522x minus4Rate466x
      (Fast6.endpoints reduced8 band8_1)))
      (Bands.join
      (Bands.prune (j:=522) (k:=466) (s:=7200) (t:=8400) (u:=8192)
      (by decide) (l:=58982400) (h:=68812800) rfl rfl plus4Rate522x minus4Rate466x
      (Fast6.endpoints reduced8 band8_2))
      (Bands.prune (j:=522) (k:=466) (s:=8400) (t:=9600) (u:=8192)
      (by decide) (l:=68812800) (h:=78643200) rfl rfl plus4Rate522x minus4Rate466x
      (Fast6.endpoints reduced8 band8_3))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 39321600 78643200 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.P23bFloor
