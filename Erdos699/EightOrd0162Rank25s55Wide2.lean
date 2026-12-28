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

private theorem reduced2 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 649963956 26378803957190 1176000 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 60 8192 9557 649963956 26378803957190 34 1176000 = true := by
  decide +kernel

private theorem band2_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 60 9557 10922 649963956 26378803957190 34 1176000 = true := by
  decide +kernel

private theorem band2_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 60 10922 12288 649963956 26378803957190 34 1176000 = true := by
  decide +kernel

private theorem band2_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 60 12288 13653 649963956 26378803957190 34 1176000 = true := by
  decide +kernel

private theorem band2_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 60 13653 15018 649963956 26378803957190 35 1176000 = true := by
  decide +kernel

private theorem band2_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 60 15018 16384 649963956 26378803957190 35 1176000 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 491520 983040 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=8192) (t:=9557) (u:=60)
      (by decide) (l:=491520) (h:=573420) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=9557) (t:=10922) (u:=60)
      (by decide) (l:=573420) (h:=655320) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_1))
      (Bands.prune (j:=0) (k:=0) (s:=10922) (t:=12288) (u:=60)
      (by decide) (l:=655320) (h:=737280) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=60)
      (by decide) (l:=737280) (h:=819180) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=60)
      (by decide) (l:=819180) (h:=901080) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_4))
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=60)
      (by decide) (l:=901080) (h:=983040) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_5)))))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 491520 983040 :=
  strip2

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
