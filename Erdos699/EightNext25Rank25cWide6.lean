module

public import Erdos699.EightNext25Rank25cWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25cFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate27x :
    Bands.exactRates (plus4.take 27) = true := by
  decide +kernel

private theorem minus4Rate34x :
    Bands.exactRates (minus4.take 34) = true := by
  decide +kernel

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 27 34)
      (Bands.reduced minus4 plus4 34 27) 962458150 29942217954316 1176000 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 27 34)
      (Bands.reduced minus4 plus4 34 27) fees4
      ((minus4.take 34).map Term.w).sum 56 1024 6144 7372 962458150 29942217954316 34 1176000 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 27 34)
      (Bands.reduced minus4 plus4 34 27) fees4
      ((minus4.take 34).map Term.w).sum 57 1024 7372 8601 962458150 29942217954316 34 1176000 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 27 34)
      (Bands.reduced minus4 plus4 34 27) fees4
      ((minus4.take 34).map Term.w).sum 57 1024 8601 9830 962458150 29942217954316 34 1176000 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 27 34)
      (Bands.reduced minus4 plus4 34 27) fees4
      ((minus4.take 34).map Term.w).sum 57 1024 9830 11059 962458150 29942217954316 34 1176000 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 27 34)
      (Bands.reduced minus4 plus4 34 27) fees4
      ((minus4.take 34).map Term.w).sum 57 1024 11059 12288 962458150 29942217954316 34 1176000 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 6291456 12582912 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=27) (k:=34) (s:=6144) (t:=7372) (u:=1024)
      (by decide) (l:=6291456) (h:=7548928) rfl rfl plus4Rate27x minus4Rate34x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.prune (j:=27) (k:=34) (s:=7372) (t:=8601) (u:=1024)
      (by decide) (l:=7548928) (h:=8807424) rfl rfl plus4Rate27x minus4Rate34x
      (Fast6.endpoints reduced6 band6_1)))
      (Bands.join
      (Bands.prune (j:=27) (k:=34) (s:=8601) (t:=9830) (u:=1024)
      (by decide) (l:=8807424) (h:=10065920) rfl rfl plus4Rate27x minus4Rate34x
      (Fast6.endpoints reduced6 band6_2))
      (Bands.join
      (Bands.prune (j:=27) (k:=34) (s:=9830) (t:=11059) (u:=1024)
      (by decide) (l:=10065920) (h:=11324416) rfl rfl plus4Rate27x minus4Rate34x
      (Fast6.endpoints reduced6 band6_3))
      (Bands.prune (j:=27) (k:=34) (s:=11059) (t:=12288) (u:=1024)
      (by decide) (l:=11324416) (h:=12582912) rfl rfl plus4Rate27x minus4Rate34x
      (Fast6.endpoints reduced6 band6_4)))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 6291456 12582912 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25cFloor
