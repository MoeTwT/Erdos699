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

private theorem plus4Rate633x :
    Bands.exactRates (plus4.take 633) = true := by
  decide +kernel

private theorem minus4Rate692x :
    Bands.exactRates (minus4.take 692) = true := by
  decide +kernel

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 633 692)
      (Bands.reduced minus4 plus4 692 633) 225523036 24421026126030 1176000 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 633 692)
      (Bands.reduced minus4 plus4 692 633) fees4
      ((minus4.take 692).map Term.w).sum 61 15360 8192 9557 225523036 24421026126030 34 1176000 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 633 692)
      (Bands.reduced minus4 plus4 692 633) fees4
      ((minus4.take 692).map Term.w).sum 61 15360 9557 10922 225523036 24421026126030 34 1176000 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 633 692)
      (Bands.reduced minus4 plus4 692 633) fees4
      ((minus4.take 692).map Term.w).sum 61 15360 10922 12288 225523036 24421026126030 34 1176000 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 633 692)
      (Bands.reduced minus4 plus4 692 633) fees4
      ((minus4.take 692).map Term.w).sum 61 15360 12288 13653 225523036 24421026126030 34 1176000 = true := by
  decide +kernel

private theorem band10_4 :
    Fast6.band (Bands.reduced plus4 minus4 633 692)
      (Bands.reduced minus4 plus4 692 633) fees4
      ((minus4.take 692).map Term.w).sum 62 15360 13653 15018 225523036 24421026126030 35 1176000 = true := by
  decide +kernel

private theorem band10_5 :
    Fast6.band (Bands.reduced plus4 minus4 633 692)
      (Bands.reduced minus4 plus4 692 633) fees4
      ((minus4.take 692).map Term.w).sum 62 15360 15018 16384 225523036 24421026126030 35 1176000 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 125829120 251658240 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=633) (k:=692) (s:=8192) (t:=9557) (u:=15360)
      (by decide) (l:=125829120) (h:=146795520) rfl rfl plus4Rate633x minus4Rate692x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.join
      (Bands.prune (j:=633) (k:=692) (s:=9557) (t:=10922) (u:=15360)
      (by decide) (l:=146795520) (h:=167761920) rfl rfl plus4Rate633x minus4Rate692x
      (Fast6.endpoints reduced10 band10_1))
      (Bands.prune (j:=633) (k:=692) (s:=10922) (t:=12288) (u:=15360)
      (by decide) (l:=167761920) (h:=188743680) rfl rfl plus4Rate633x minus4Rate692x
      (Fast6.endpoints reduced10 band10_2))))
      (Bands.join
      (Bands.prune (j:=633) (k:=692) (s:=12288) (t:=13653) (u:=15360)
      (by decide) (l:=188743680) (h:=209710080) rfl rfl plus4Rate633x minus4Rate692x
      (Fast6.endpoints reduced10 band10_3))
      (Bands.join
      (Bands.prune (j:=633) (k:=692) (s:=13653) (t:=15018) (u:=15360)
      (by decide) (l:=209710080) (h:=230676480) rfl rfl plus4Rate633x minus4Rate692x
      (Fast6.endpoints reduced10 band10_4))
      (Bands.prune (j:=633) (k:=692) (s:=15018) (t:=16384) (u:=15360)
      (by decide) (l:=230676480) (h:=251658240) rfl rfl plus4Rate633x minus4Rate692x
      (Fast6.endpoints reduced10 band10_5)))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 125829120 251658240 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s55Floor
