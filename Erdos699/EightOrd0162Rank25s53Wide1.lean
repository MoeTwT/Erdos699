module

public import Erdos699.EightOrd0162Rank25s53Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s53Floor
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

private theorem reduced1 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 682241750 26936655050720 1176000 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 32 12288 13653 682241750 26936655050720 34 1176000 = true := by
  decide +kernel

private theorem band1_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 32 13653 15018 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band1_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 32 15018 16384 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band1_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 32 16384 17749 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band1_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 32 17749 19114 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band1_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 32 19114 20480 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band1_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 32 20480 21845 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band1_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 32 21845 23210 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band1_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 32 23210 24576 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem strip1 : Bands.Band plus4 minus4 fees4 0 393216 786432 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=32)
      (by decide) (l:=393216) (h:=436896) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_0))
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=32)
      (by decide) (l:=436896) (h:=480576) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=32)
      (by decide) (l:=480576) (h:=524288) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_2))
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=32)
      (by decide) (l:=524288) (h:=567968) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=32)
      (by decide) (l:=567968) (h:=611648) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_4))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=32)
      (by decide) (l:=611648) (h:=655360) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=32)
      (by decide) (l:=655360) (h:=699040) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=32)
      (by decide) (l:=699040) (h:=742720) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_7))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=32)
      (by decide) (l:=742720) (h:=786432) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_8))))))

theorem wide1 : Bands.Band plus4 minus4 fees4 0 393216 786432 :=
  strip1

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s53Floor
