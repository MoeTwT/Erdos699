module

public import Erdos699.EightNext25Rank25bWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate1012x :
    Bands.exactRates (plus4.take 1012) = true := by
  decide +kernel

private theorem minus4Rate1015x :
    Bands.exactRates (minus4.take 1015) = true := by
  decide +kernel

private theorem reduced11 :
    Fast6.ready (Bands.reduced plus4 minus4 1012 1015)
      (Bands.reduced minus4 plus4 1015 1012) 265849891 37101939086749 1176000 = true := by
  decide +kernel

private theorem band11_0 :
    Fast6.band (Bands.reduced plus4 minus4 1012 1015)
      (Bands.reduced minus4 plus4 1015 1012) fees4
      ((minus4.take 1015).map Term.w).sum 61 32768 6144 7372 265849891 37101939086749 34 1176000 = true := by
  decide +kernel

private theorem band11_1 :
    Fast6.band (Bands.reduced plus4 minus4 1012 1015)
      (Bands.reduced minus4 plus4 1015 1012) fees4
      ((minus4.take 1015).map Term.w).sum 62 32768 7372 8601 265849891 37101939086749 34 1176000 = true := by
  decide +kernel

private theorem band11_2 :
    Fast6.band (Bands.reduced plus4 minus4 1012 1015)
      (Bands.reduced minus4 plus4 1015 1012) fees4
      ((minus4.take 1015).map Term.w).sum 62 32768 8601 9830 265849891 37101939086749 34 1176000 = true := by
  decide +kernel

private theorem band11_3 :
    Fast6.band (Bands.reduced plus4 minus4 1012 1015)
      (Bands.reduced minus4 plus4 1015 1012) fees4
      ((minus4.take 1015).map Term.w).sum 62 32768 9830 11059 265849891 37101939086749 34 1176000 = true := by
  decide +kernel

private theorem band11_4 :
    Fast6.band (Bands.reduced plus4 minus4 1012 1015)
      (Bands.reduced minus4 plus4 1015 1012) fees4
      ((minus4.take 1015).map Term.w).sum 62 32768 11059 12288 265849891 37101939086749 34 1176000 = true := by
  decide +kernel

private theorem strip11 : Bands.Band plus4 minus4 fees4 0 201326592 402653184 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=1012) (k:=1015) (s:=6144) (t:=7372) (u:=32768)
      (by decide) (l:=201326592) (h:=241565696) rfl rfl plus4Rate1012x minus4Rate1015x
      (Fast6.endpoints reduced11 band11_0))
      (Bands.prune (j:=1012) (k:=1015) (s:=7372) (t:=8601) (u:=32768)
      (by decide) (l:=241565696) (h:=281837568) rfl rfl plus4Rate1012x minus4Rate1015x
      (Fast6.endpoints reduced11 band11_1)))
      (Bands.join
      (Bands.prune (j:=1012) (k:=1015) (s:=8601) (t:=9830) (u:=32768)
      (by decide) (l:=281837568) (h:=322109440) rfl rfl plus4Rate1012x minus4Rate1015x
      (Fast6.endpoints reduced11 band11_2))
      (Bands.join
      (Bands.prune (j:=1012) (k:=1015) (s:=9830) (t:=11059) (u:=32768)
      (by decide) (l:=322109440) (h:=362381312) rfl rfl plus4Rate1012x minus4Rate1015x
      (Fast6.endpoints reduced11 band11_3))
      (Bands.prune (j:=1012) (k:=1015) (s:=11059) (t:=12288) (u:=32768)
      (by decide) (l:=362381312) (h:=402653184) rfl rfl plus4Rate1012x minus4Rate1015x
      (Fast6.endpoints reduced11 band11_4)))))

theorem wide11 : Bands.Band plus4 minus4 fees4 0 201326592 402653184 :=
  strip11

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
