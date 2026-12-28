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

private theorem plus4Rate12x :
    Bands.exactRates (plus4.take 12) = true := by
  decide +kernel

private theorem minus4Rate14x :
    Bands.exactRates (minus4.take 14) = true := by
  decide +kernel

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 12 14)
      (Bands.reduced minus4 plus4 14 12) 1882320623 13651208919083 145600 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 12 14)
      (Bands.reduced minus4 plus4 14 12) fees4
      ((minus4.take 14).map Term.w).sum 51 512 3072 4096 1882320623 13651208919083 30 145600 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 12 14)
      (Bands.reduced minus4 plus4 14 12) fees4
      ((minus4.take 14).map Term.w).sum 51 512 4096 5120 1882320623 13651208919083 30 145600 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 12 14)
      (Bands.reduced minus4 plus4 14 12) fees4
      ((minus4.take 14).map Term.w).sum 51 512 5120 6144 1882320623 13651208919083 30 145600 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 1572864 3145728 :=
  (Bands.join
      (Bands.prune (j:=12) (k:=14) (s:=3072) (t:=4096) (u:=512)
      (by decide) (l:=1572864) (h:=2097152) rfl rfl plus4Rate12x minus4Rate14x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.join
      (Bands.prune (j:=12) (k:=14) (s:=4096) (t:=5120) (u:=512)
      (by decide) (l:=2097152) (h:=2621440) rfl rfl plus4Rate12x minus4Rate14x
      (Fast6.endpoints reduced6 band6_1))
      (Bands.prune (j:=12) (k:=14) (s:=5120) (t:=6144) (u:=512)
      (by decide) (l:=2621440) (h:=3145728) rfl rfl plus4Rate12x minus4Rate14x
      (Fast6.endpoints reduced6 band6_2))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 1572864 3145728 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25eFloor
