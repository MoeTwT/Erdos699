module

public import Erdos699.EightOrd0162Rank23s42Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate23x :
    Bands.exactRates (plus4.take 23) = true := by
  decide +kernel

private theorem minus4Rate53x :
    Bands.exactRates (minus4.take 53) = true := by
  decide +kernel

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 23 53)
      (Bands.reduced minus4 plus4 53 23) 486783002 34132366330899 3565334 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 23 53)
      (Bands.reduced minus4 plus4 53 23) fees4
      ((minus4.take 53).map Term.w).sum 59 1024 12288 13653 486783002 34132366330899 36 3565334 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 23 53)
      (Bands.reduced minus4 plus4 53 23) fees4
      ((minus4.take 53).map Term.w).sum 59 1024 13653 15018 486783002 34132366330899 36 3565334 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 23 53)
      (Bands.reduced minus4 plus4 53 23) fees4
      ((minus4.take 53).map Term.w).sum 60 1024 15018 16384 486783002 34132366330899 36 3565334 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 23 53)
      (Bands.reduced minus4 plus4 53 23) fees4
      ((minus4.take 53).map Term.w).sum 60 1024 16384 17749 486783002 34132366330899 36 3565334 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 23 53)
      (Bands.reduced minus4 plus4 53 23) fees4
      ((minus4.take 53).map Term.w).sum 60 1024 17749 19114 486783002 34132366330899 36 3565334 = true := by
  decide +kernel

private theorem band6_5 :
    Fast6.band (Bands.reduced plus4 minus4 23 53)
      (Bands.reduced minus4 plus4 53 23) fees4
      ((minus4.take 53).map Term.w).sum 61 1024 19114 20480 486783002 34132366330899 37 3565334 = true := by
  decide +kernel

private theorem band6_6 :
    Fast6.band (Bands.reduced plus4 minus4 23 53)
      (Bands.reduced minus4 plus4 53 23) fees4
      ((minus4.take 53).map Term.w).sum 61 1024 20480 21845 486783002 34132366330899 37 3565334 = true := by
  decide +kernel

private theorem band6_7 :
    Fast6.band (Bands.reduced plus4 minus4 23 53)
      (Bands.reduced minus4 plus4 53 23) fees4
      ((minus4.take 53).map Term.w).sum 61 1024 21845 23210 486783002 34132366330899 37 3565334 = true := by
  decide +kernel

private theorem band6_8 :
    Fast6.band (Bands.reduced plus4 minus4 23 53)
      (Bands.reduced minus4 plus4 53 23) fees4
      ((minus4.take 53).map Term.w).sum 61 1024 23210 24576 486783002 34132366330899 37 3565334 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 12582912 25165824 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=23) (k:=53) (s:=12288) (t:=13653) (u:=1024)
      (by decide) (l:=12582912) (h:=13980672) rfl rfl plus4Rate23x minus4Rate53x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.prune (j:=23) (k:=53) (s:=13653) (t:=15018) (u:=1024)
      (by decide) (l:=13980672) (h:=15378432) rfl rfl plus4Rate23x minus4Rate53x
      (Fast6.endpoints reduced6 band6_1)))
      (Bands.join
      (Bands.prune (j:=23) (k:=53) (s:=15018) (t:=16384) (u:=1024)
      (by decide) (l:=15378432) (h:=16777216) rfl rfl plus4Rate23x minus4Rate53x
      (Fast6.endpoints reduced6 band6_2))
      (Bands.prune (j:=23) (k:=53) (s:=16384) (t:=17749) (u:=1024)
      (by decide) (l:=16777216) (h:=18174976) rfl rfl plus4Rate23x minus4Rate53x
      (Fast6.endpoints reduced6 band6_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=23) (k:=53) (s:=17749) (t:=19114) (u:=1024)
      (by decide) (l:=18174976) (h:=19572736) rfl rfl plus4Rate23x minus4Rate53x
      (Fast6.endpoints reduced6 band6_4))
      (Bands.prune (j:=23) (k:=53) (s:=19114) (t:=20480) (u:=1024)
      (by decide) (l:=19572736) (h:=20971520) rfl rfl plus4Rate23x minus4Rate53x
      (Fast6.endpoints reduced6 band6_5)))
      (Bands.join
      (Bands.prune (j:=23) (k:=53) (s:=20480) (t:=21845) (u:=1024)
      (by decide) (l:=20971520) (h:=22369280) rfl rfl plus4Rate23x minus4Rate53x
      (Fast6.endpoints reduced6 band6_6))
      (Bands.join
      (Bands.prune (j:=23) (k:=53) (s:=21845) (t:=23210) (u:=1024)
      (by decide) (l:=22369280) (h:=23767040) rfl rfl plus4Rate23x minus4Rate53x
      (Fast6.endpoints reduced6 band6_7))
      (Bands.prune (j:=23) (k:=53) (s:=23210) (t:=24576) (u:=1024)
      (by decide) (l:=23767040) (h:=25165824) rfl rfl plus4Rate23x minus4Rate53x
      (Fast6.endpoints reduced6 band6_8))))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 12582912 25165824 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
