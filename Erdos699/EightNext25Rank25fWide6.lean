module

public import Erdos699.EightNext25Rank25fWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate7x :
    Bands.exactRates (plus4.take 7) = true := by
  decide +kernel

private theorem minus4Rate14x :
    Bands.exactRates (minus4.take 14) = true := by
  decide +kernel

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 7 14)
      (Bands.reduced minus4 plus4 14 7) 1178586106 31320913646720 1176000 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 7 14)
      (Bands.reduced minus4 plus4 14 7) fees4
      ((minus4.take 14).map Term.w).sum 57 768 12288 13653 1178586106 31320913646720 34 1176000 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 7 14)
      (Bands.reduced minus4 plus4 14 7) fees4
      ((minus4.take 14).map Term.w).sum 58 768 13653 15018 1178586106 31320913646720 35 1176000 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 7 14)
      (Bands.reduced minus4 plus4 14 7) fees4
      ((minus4.take 14).map Term.w).sum 58 768 15018 16384 1178586106 31320913646720 35 1176000 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 7 14)
      (Bands.reduced minus4 plus4 14 7) fees4
      ((minus4.take 14).map Term.w).sum 58 768 16384 17749 1178586106 31320913646720 35 1176000 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 7 14)
      (Bands.reduced minus4 plus4 14 7) fees4
      ((minus4.take 14).map Term.w).sum 58 768 17749 19114 1178586106 31320913646720 35 1176000 = true := by
  decide +kernel

private theorem band6_5 :
    Fast6.band (Bands.reduced plus4 minus4 7 14)
      (Bands.reduced minus4 plus4 14 7) fees4
      ((minus4.take 14).map Term.w).sum 58 768 19114 20480 1178586106 31320913646720 35 1176000 = true := by
  decide +kernel

private theorem band6_6 :
    Fast6.band (Bands.reduced plus4 minus4 7 14)
      (Bands.reduced minus4 plus4 14 7) fees4
      ((minus4.take 14).map Term.w).sum 58 768 20480 21845 1178586106 31320913646720 35 1176000 = true := by
  decide +kernel

private theorem band6_7 :
    Fast6.band (Bands.reduced plus4 minus4 7 14)
      (Bands.reduced minus4 plus4 14 7) fees4
      ((minus4.take 14).map Term.w).sum 59 768 21845 23210 1178586106 31320913646720 35 1176000 = true := by
  decide +kernel

private theorem band6_8 :
    Fast6.band (Bands.reduced plus4 minus4 7 14)
      (Bands.reduced minus4 plus4 14 7) fees4
      ((minus4.take 14).map Term.w).sum 59 768 23210 24576 1178586106 31320913646720 35 1176000 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 9437184 18874368 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=7) (k:=14) (s:=12288) (t:=13653) (u:=768)
      (by decide) (l:=9437184) (h:=10485504) rfl rfl plus4Rate7x minus4Rate14x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.prune (j:=7) (k:=14) (s:=13653) (t:=15018) (u:=768)
      (by decide) (l:=10485504) (h:=11533824) rfl rfl plus4Rate7x minus4Rate14x
      (Fast6.endpoints reduced6 band6_1)))
      (Bands.join
      (Bands.prune (j:=7) (k:=14) (s:=15018) (t:=16384) (u:=768)
      (by decide) (l:=11533824) (h:=12582912) rfl rfl plus4Rate7x minus4Rate14x
      (Fast6.endpoints reduced6 band6_2))
      (Bands.prune (j:=7) (k:=14) (s:=16384) (t:=17749) (u:=768)
      (by decide) (l:=12582912) (h:=13631232) rfl rfl plus4Rate7x minus4Rate14x
      (Fast6.endpoints reduced6 band6_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=7) (k:=14) (s:=17749) (t:=19114) (u:=768)
      (by decide) (l:=13631232) (h:=14679552) rfl rfl plus4Rate7x minus4Rate14x
      (Fast6.endpoints reduced6 band6_4))
      (Bands.prune (j:=7) (k:=14) (s:=19114) (t:=20480) (u:=768)
      (by decide) (l:=14679552) (h:=15728640) rfl rfl plus4Rate7x minus4Rate14x
      (Fast6.endpoints reduced6 band6_5)))
      (Bands.join
      (Bands.prune (j:=7) (k:=14) (s:=20480) (t:=21845) (u:=768)
      (by decide) (l:=15728640) (h:=16776960) rfl rfl plus4Rate7x minus4Rate14x
      (Fast6.endpoints reduced6 band6_6))
      (Bands.join
      (Bands.prune (j:=7) (k:=14) (s:=21845) (t:=23210) (u:=768)
      (by decide) (l:=16776960) (h:=17825280) rfl rfl plus4Rate7x minus4Rate14x
      (Fast6.endpoints reduced6 band6_7))
      (Bands.prune (j:=7) (k:=14) (s:=23210) (t:=24576) (u:=768)
      (by decide) (l:=17825280) (h:=18874368) rfl rfl plus4Rate7x minus4Rate14x
      (Fast6.endpoints reduced6 band6_8))))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 9437184 18874368 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25fFloor
