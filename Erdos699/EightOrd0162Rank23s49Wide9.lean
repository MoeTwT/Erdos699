module

public import Erdos699.EightOrd0162Rank23s49Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s49Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate625x :
    Bands.exactRates (plus4.take 625) = true := by
  decide +kernel

private theorem minus4Rate606x :
    Bands.exactRates (minus4.take 606) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 625 606)
      (Bands.reduced minus4 plus4 606 625) 211182695 15940353969938 1170589 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 625 606)
      (Bands.reduced minus4 plus4 606 625) fees4
      ((minus4.take 606).map Term.w).sum 60 6144 12288 13653 211182695 15940353969938 34 1170589 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 625 606)
      (Bands.reduced minus4 plus4 606 625) fees4
      ((minus4.take 606).map Term.w).sum 61 6144 13653 15018 211182695 15940353969938 35 1170589 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 625 606)
      (Bands.reduced minus4 plus4 606 625) fees4
      ((minus4.take 606).map Term.w).sum 61 6144 15018 16384 211182695 15940353969938 35 1170589 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 625 606)
      (Bands.reduced minus4 plus4 606 625) fees4
      ((minus4.take 606).map Term.w).sum 61 6144 16384 17749 211182695 15940353969938 35 1170589 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 625 606)
      (Bands.reduced minus4 plus4 606 625) fees4
      ((minus4.take 606).map Term.w).sum 61 6144 17749 19114 211182695 15940353969938 35 1170589 = true := by
  decide +kernel

private theorem band9_5 :
    Fast6.band (Bands.reduced plus4 minus4 625 606)
      (Bands.reduced minus4 plus4 606 625) fees4
      ((minus4.take 606).map Term.w).sum 61 6144 19114 20480 211182695 15940353969938 35 1170589 = true := by
  decide +kernel

private theorem band9_6 :
    Fast6.band (Bands.reduced plus4 minus4 625 606)
      (Bands.reduced minus4 plus4 606 625) fees4
      ((minus4.take 606).map Term.w).sum 61 6144 20480 21845 211182695 15940353969938 35 1170589 = true := by
  decide +kernel

private theorem band9_7 :
    Fast6.band (Bands.reduced plus4 minus4 625 606)
      (Bands.reduced minus4 plus4 606 625) fees4
      ((minus4.take 606).map Term.w).sum 62 6144 21845 23210 211182695 15940353969938 35 1170589 = true := by
  decide +kernel

private theorem band9_8 :
    Fast6.band (Bands.reduced plus4 minus4 625 606)
      (Bands.reduced minus4 plus4 606 625) fees4
      ((minus4.take 606).map Term.w).sum 62 6144 23210 24576 211182695 15940353969938 35 1170589 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 75497472 150994944 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=625) (k:=606) (s:=12288) (t:=13653) (u:=6144)
      (by decide) (l:=75497472) (h:=83884032) rfl rfl plus4Rate625x minus4Rate606x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.prune (j:=625) (k:=606) (s:=13653) (t:=15018) (u:=6144)
      (by decide) (l:=83884032) (h:=92270592) rfl rfl plus4Rate625x minus4Rate606x
      (Fast6.endpoints reduced9 band9_1)))
      (Bands.join
      (Bands.prune (j:=625) (k:=606) (s:=15018) (t:=16384) (u:=6144)
      (by decide) (l:=92270592) (h:=100663296) rfl rfl plus4Rate625x minus4Rate606x
      (Fast6.endpoints reduced9 band9_2))
      (Bands.prune (j:=625) (k:=606) (s:=16384) (t:=17749) (u:=6144)
      (by decide) (l:=100663296) (h:=109049856) rfl rfl plus4Rate625x minus4Rate606x
      (Fast6.endpoints reduced9 band9_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=625) (k:=606) (s:=17749) (t:=19114) (u:=6144)
      (by decide) (l:=109049856) (h:=117436416) rfl rfl plus4Rate625x minus4Rate606x
      (Fast6.endpoints reduced9 band9_4))
      (Bands.prune (j:=625) (k:=606) (s:=19114) (t:=20480) (u:=6144)
      (by decide) (l:=117436416) (h:=125829120) rfl rfl plus4Rate625x minus4Rate606x
      (Fast6.endpoints reduced9 band9_5)))
      (Bands.join
      (Bands.prune (j:=625) (k:=606) (s:=20480) (t:=21845) (u:=6144)
      (by decide) (l:=125829120) (h:=134215680) rfl rfl plus4Rate625x minus4Rate606x
      (Fast6.endpoints reduced9 band9_6))
      (Bands.join
      (Bands.prune (j:=625) (k:=606) (s:=21845) (t:=23210) (u:=6144)
      (by decide) (l:=134215680) (h:=142602240) rfl rfl plus4Rate625x minus4Rate606x
      (Fast6.endpoints reduced9 band9_7))
      (Bands.prune (j:=625) (k:=606) (s:=23210) (t:=24576) (u:=6144)
      (by decide) (l:=142602240) (h:=150994944) rfl rfl plus4Rate625x minus4Rate606x
      (Fast6.endpoints reduced9 band9_8))))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 75497472 150994944 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s49Floor
