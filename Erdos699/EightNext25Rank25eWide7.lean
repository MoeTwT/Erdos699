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

private theorem plus4Rate41x :
    Bands.exactRates (plus4.take 41) = true := by
  decide +kernel

private theorem minus4Rate104x :
    Bands.exactRates (minus4.take 104) = true := by
  decide +kernel

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 41 104)
      (Bands.reduced minus4 plus4 104 41) 1518000502 13409486241429 145600 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 41 104)
      (Bands.reduced minus4 plus4 104 41) fees4
      ((minus4.take 104).map Term.w).sum 52 1024 3072 4096 1518000502 13409486241429 30 145600 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 41 104)
      (Bands.reduced minus4 plus4 104 41) fees4
      ((minus4.take 104).map Term.w).sum 52 1024 4096 5120 1518000502 13409486241429 30 145600 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 41 104)
      (Bands.reduced minus4 plus4 104 41) fees4
      ((minus4.take 104).map Term.w).sum 52 1024 5120 6144 1518000502 13409486241429 30 145600 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 3145728 6291456 :=
  (Bands.join
      (Bands.prune (j:=41) (k:=104) (s:=3072) (t:=4096) (u:=1024)
      (by decide) (l:=3145728) (h:=4194304) rfl rfl plus4Rate41x minus4Rate104x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.join
      (Bands.prune (j:=41) (k:=104) (s:=4096) (t:=5120) (u:=1024)
      (by decide) (l:=4194304) (h:=5242880) rfl rfl plus4Rate41x minus4Rate104x
      (Fast6.endpoints reduced7 band7_1))
      (Bands.prune (j:=41) (k:=104) (s:=5120) (t:=6144) (u:=1024)
      (by decide) (l:=5242880) (h:=6291456) rfl rfl plus4Rate41x minus4Rate104x
      (Fast6.endpoints reduced7 band7_2))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 3145728 6291456 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25eFloor
