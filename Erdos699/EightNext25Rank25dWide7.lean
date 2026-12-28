module

public import Erdos699.EightNext25Rank25dWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25dFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate48x :
    Bands.exactRates (plus4.take 48) = true := by
  decide +kernel

private theorem minus4Rate87x :
    Bands.exactRates (minus4.take 87) = true := by
  decide +kernel

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 48 87)
      (Bands.reduced minus4 plus4 87 48) 509573366 25885927631612 1176000 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 48 87)
      (Bands.reduced minus4 plus4 87 48) fees4
      ((minus4.take 87).map Term.w).sum 57 2048 6144 7372 509573366 25885927631612 34 1176000 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 48 87)
      (Bands.reduced minus4 plus4 87 48) fees4
      ((minus4.take 87).map Term.w).sum 58 2048 7372 8601 509573366 25885927631612 34 1176000 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 48 87)
      (Bands.reduced minus4 plus4 87 48) fees4
      ((minus4.take 87).map Term.w).sum 58 2048 8601 9830 509573366 25885927631612 34 1176000 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 48 87)
      (Bands.reduced minus4 plus4 87 48) fees4
      ((minus4.take 87).map Term.w).sum 58 2048 9830 11059 509573366 25885927631612 34 1176000 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 48 87)
      (Bands.reduced minus4 plus4 87 48) fees4
      ((minus4.take 87).map Term.w).sum 58 2048 11059 12288 509573366 25885927631612 34 1176000 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 12582912 25165824 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=48) (k:=87) (s:=6144) (t:=7372) (u:=2048)
      (by decide) (l:=12582912) (h:=15097856) rfl rfl plus4Rate48x minus4Rate87x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.prune (j:=48) (k:=87) (s:=7372) (t:=8601) (u:=2048)
      (by decide) (l:=15097856) (h:=17614848) rfl rfl plus4Rate48x minus4Rate87x
      (Fast6.endpoints reduced7 band7_1)))
      (Bands.join
      (Bands.prune (j:=48) (k:=87) (s:=8601) (t:=9830) (u:=2048)
      (by decide) (l:=17614848) (h:=20131840) rfl rfl plus4Rate48x minus4Rate87x
      (Fast6.endpoints reduced7 band7_2))
      (Bands.join
      (Bands.prune (j:=48) (k:=87) (s:=9830) (t:=11059) (u:=2048)
      (by decide) (l:=20131840) (h:=22648832) rfl rfl plus4Rate48x minus4Rate87x
      (Fast6.endpoints reduced7 band7_3))
      (Bands.prune (j:=48) (k:=87) (s:=11059) (t:=12288) (u:=2048)
      (by decide) (l:=22648832) (h:=25165824) rfl rfl plus4Rate48x minus4Rate87x
      (Fast6.endpoints reduced7 band7_4)))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 12582912 25165824 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25dFloor
