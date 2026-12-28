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

private theorem plus4Rate602x :
    Bands.exactRates (plus4.take 602) = true := by
  decide +kernel

private theorem minus4Rate622x :
    Bands.exactRates (minus4.take 622) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 602 622)
      (Bands.reduced minus4 plus4 622 602) 228007297 33280490891143 3565334 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 602 622)
      (Bands.reduced minus4 plus4 622 602) fees4
      ((minus4.take 622).map Term.w).sum 62 8192 12288 13653 228007297 33280490891143 36 3565334 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 602 622)
      (Bands.reduced minus4 plus4 622 602) fees4
      ((minus4.take 622).map Term.w).sum 62 8192 13653 15018 228007297 33280490891143 36 3565334 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 602 622)
      (Bands.reduced minus4 plus4 622 602) fees4
      ((minus4.take 622).map Term.w).sum 63 8192 15018 16384 228007297 33280490891143 36 3565334 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 602 622)
      (Bands.reduced minus4 plus4 622 602) fees4
      ((minus4.take 622).map Term.w).sum 63 8192 16384 17749 228007297 33280490891143 36 3565334 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 602 622)
      (Bands.reduced minus4 plus4 622 602) fees4
      ((minus4.take 622).map Term.w).sum 63 8192 17749 19114 228007297 33280490891143 36 3565334 = true := by
  decide +kernel

private theorem band9_5 :
    Fast6.band (Bands.reduced plus4 minus4 602 622)
      (Bands.reduced minus4 plus4 622 602) fees4
      ((minus4.take 622).map Term.w).sum 64 8192 19114 20480 228007297 33280490891143 37 3565334 = true := by
  decide +kernel

private theorem band9_6 :
    Fast6.band (Bands.reduced plus4 minus4 602 622)
      (Bands.reduced minus4 plus4 622 602) fees4
      ((minus4.take 622).map Term.w).sum 64 8192 20480 21845 228007297 33280490891143 37 3565334 = true := by
  decide +kernel

private theorem band9_7 :
    Fast6.band (Bands.reduced plus4 minus4 602 622)
      (Bands.reduced minus4 plus4 622 602) fees4
      ((minus4.take 622).map Term.w).sum 64 8192 21845 23210 228007297 33280490891143 37 3565334 = true := by
  decide +kernel

private theorem band9_8 :
    Fast6.band (Bands.reduced plus4 minus4 602 622)
      (Bands.reduced minus4 plus4 622 602) fees4
      ((minus4.take 622).map Term.w).sum 64 8192 23210 24576 228007297 33280490891143 37 3565334 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 100663296 201326592 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=602) (k:=622) (s:=12288) (t:=13653) (u:=8192)
      (by decide) (l:=100663296) (h:=111845376) rfl rfl plus4Rate602x minus4Rate622x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.prune (j:=602) (k:=622) (s:=13653) (t:=15018) (u:=8192)
      (by decide) (l:=111845376) (h:=123027456) rfl rfl plus4Rate602x minus4Rate622x
      (Fast6.endpoints reduced9 band9_1)))
      (Bands.join
      (Bands.prune (j:=602) (k:=622) (s:=15018) (t:=16384) (u:=8192)
      (by decide) (l:=123027456) (h:=134217728) rfl rfl plus4Rate602x minus4Rate622x
      (Fast6.endpoints reduced9 band9_2))
      (Bands.prune (j:=602) (k:=622) (s:=16384) (t:=17749) (u:=8192)
      (by decide) (l:=134217728) (h:=145399808) rfl rfl plus4Rate602x minus4Rate622x
      (Fast6.endpoints reduced9 band9_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=602) (k:=622) (s:=17749) (t:=19114) (u:=8192)
      (by decide) (l:=145399808) (h:=156581888) rfl rfl plus4Rate602x minus4Rate622x
      (Fast6.endpoints reduced9 band9_4))
      (Bands.prune (j:=602) (k:=622) (s:=19114) (t:=20480) (u:=8192)
      (by decide) (l:=156581888) (h:=167772160) rfl rfl plus4Rate602x minus4Rate622x
      (Fast6.endpoints reduced9 band9_5)))
      (Bands.join
      (Bands.prune (j:=602) (k:=622) (s:=20480) (t:=21845) (u:=8192)
      (by decide) (l:=167772160) (h:=178954240) rfl rfl plus4Rate602x minus4Rate622x
      (Fast6.endpoints reduced9 band9_6))
      (Bands.join
      (Bands.prune (j:=602) (k:=622) (s:=21845) (t:=23210) (u:=8192)
      (by decide) (l:=178954240) (h:=190136320) rfl rfl plus4Rate602x minus4Rate622x
      (Fast6.endpoints reduced9 band9_7))
      (Bands.prune (j:=602) (k:=622) (s:=23210) (t:=24576) (u:=8192)
      (by decide) (l:=190136320) (h:=201326592) rfl rfl plus4Rate602x minus4Rate622x
      (Fast6.endpoints reduced9 band9_8))))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 100663296 201326592 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s42Floor
