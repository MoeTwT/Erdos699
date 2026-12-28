module

public import Erdos699.EightOrd0162Rank25s55Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate0x :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 649963956 26378803957190 1176000 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 960 8192 9557 649963956 26378803957190 34 1176000 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 960 9557 10922 649963956 26378803957190 34 1176000 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 960 10922 12288 649963956 26378803957190 34 1176000 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 960 12288 13653 649963956 26378803957190 34 1176000 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 960 13653 15018 649963956 26378803957190 35 1176000 = true := by
  decide +kernel

private theorem band6_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 960 15018 16384 649963956 26378803957190 35 1176000 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 7864320 15728640 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=8192) (t:=9557) (u:=960)
      (by decide) (l:=7864320) (h:=9174720) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=9557) (t:=10922) (u:=960)
      (by decide) (l:=9174720) (h:=10485120) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_1))
      (Bands.prune (j:=0) (k:=0) (s:=10922) (t:=12288) (u:=960)
      (by decide) (l:=10485120) (h:=11796480) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=960)
      (by decide) (l:=11796480) (h:=13106880) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=960)
      (by decide) (l:=13106880) (h:=14417280) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_4))
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=960)
      (by decide) (l:=14417280) (h:=15728640) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced6 band6_5)))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 7864320 15728640 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
