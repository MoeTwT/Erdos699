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

private theorem plus4Rate8x :
    Bands.exactRates (plus4.take 8) = true := by
  decide +kernel

private theorem minus4Rate12x :
    Bands.exactRates (minus4.take 12) = true := by
  decide +kernel

private theorem reduced5 :
    Fast6.ready (Bands.reduced plus4 minus4 8 12)
      (Bands.reduced minus4 plus4 12 8) 1095920921 30028930951281 1176000 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 8 12)
      (Bands.reduced minus4 plus4 12 8) fees4
      ((minus4.take 12).map Term.w).sum 55 512 6144 7372 1095920921 30028930951281 34 1176000 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 8 12)
      (Bands.reduced minus4 plus4 12 8) fees4
      ((minus4.take 12).map Term.w).sum 56 512 7372 8601 1095920921 30028930951281 34 1176000 = true := by
  decide +kernel

private theorem band5_2 :
    Fast6.band (Bands.reduced plus4 minus4 8 12)
      (Bands.reduced minus4 plus4 12 8) fees4
      ((minus4.take 12).map Term.w).sum 56 512 8601 9830 1095920921 30028930951281 34 1176000 = true := by
  decide +kernel

private theorem band5_3 :
    Fast6.band (Bands.reduced plus4 minus4 8 12)
      (Bands.reduced minus4 plus4 12 8) fees4
      ((minus4.take 12).map Term.w).sum 56 512 9830 11059 1095920921 30028930951281 34 1176000 = true := by
  decide +kernel

private theorem band5_4 :
    Fast6.band (Bands.reduced plus4 minus4 8 12)
      (Bands.reduced minus4 plus4 12 8) fees4
      ((minus4.take 12).map Term.w).sum 56 512 11059 12288 1095920921 30028930951281 34 1176000 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 3145728 6291456 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=8) (k:=12) (s:=6144) (t:=7372) (u:=512)
      (by decide) (l:=3145728) (h:=3774464) rfl rfl plus4Rate8x minus4Rate12x
      (Fast6.endpoints reduced5 band5_0))
      (Bands.prune (j:=8) (k:=12) (s:=7372) (t:=8601) (u:=512)
      (by decide) (l:=3774464) (h:=4403712) rfl rfl plus4Rate8x minus4Rate12x
      (Fast6.endpoints reduced5 band5_1)))
      (Bands.join
      (Bands.prune (j:=8) (k:=12) (s:=8601) (t:=9830) (u:=512)
      (by decide) (l:=4403712) (h:=5032960) rfl rfl plus4Rate8x minus4Rate12x
      (Fast6.endpoints reduced5 band5_2))
      (Bands.join
      (Bands.prune (j:=8) (k:=12) (s:=9830) (t:=11059) (u:=512)
      (by decide) (l:=5032960) (h:=5662208) rfl rfl plus4Rate8x minus4Rate12x
      (Fast6.endpoints reduced5 band5_3))
      (Bands.prune (j:=8) (k:=12) (s:=11059) (t:=12288) (u:=512)
      (by decide) (l:=5662208) (h:=6291456) rfl rfl plus4Rate8x minus4Rate12x
      (Fast6.endpoints reduced5 band5_4)))))

theorem wide5 : Bands.Band plus4 minus4 fees4 0 3145728 6291456 :=
  strip5

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25cFloor
