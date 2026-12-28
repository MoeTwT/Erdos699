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

private theorem reduced5 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 649963956 26378803957190 1176000 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 480 8192 9557 649963956 26378803957190 34 1176000 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 480 9557 10922 649963956 26378803957190 34 1176000 = true := by
  decide +kernel

private theorem band5_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 480 10922 12288 649963956 26378803957190 34 1176000 = true := by
  decide +kernel

private theorem band5_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 480 12288 13653 649963956 26378803957190 34 1176000 = true := by
  decide +kernel

private theorem band5_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 480 13653 15018 649963956 26378803957190 35 1176000 = true := by
  decide +kernel

private theorem band5_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 480 15018 16384 649963956 26378803957190 35 1176000 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 3932160 7864320 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=8192) (t:=9557) (u:=480)
      (by decide) (l:=3932160) (h:=4587360) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_0))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=9557) (t:=10922) (u:=480)
      (by decide) (l:=4587360) (h:=5242560) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_1))
      (Bands.prune (j:=0) (k:=0) (s:=10922) (t:=12288) (u:=480)
      (by decide) (l:=5242560) (h:=5898240) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_2))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=480)
      (by decide) (l:=5898240) (h:=6553440) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_3))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=480)
      (by decide) (l:=6553440) (h:=7208640) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_4))
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=480)
      (by decide) (l:=7208640) (h:=7864320) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_5)))))

theorem wide5 : Bands.Band plus4 minus4 fees4 0 3932160 7864320 :=
  strip5

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
