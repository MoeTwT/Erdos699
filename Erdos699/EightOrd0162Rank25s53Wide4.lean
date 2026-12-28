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

private theorem reduced4 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 682241750 26936655050720 1176000 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 256 12288 13653 682241750 26936655050720 34 1176000 = true := by
  decide +kernel

private theorem band4_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 256 13653 15018 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band4_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 15018 16384 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band4_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 16384 17749 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band4_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 17749 19114 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band4_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 19114 20480 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band4_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 20480 21845 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band4_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 21845 23210 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band4_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 256 23210 24576 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem strip4 : Bands.Band plus4 minus4 fees4 0 3145728 6291456 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=256)
      (by decide) (l:=3145728) (h:=3495168) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_0))
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=256)
      (by decide) (l:=3495168) (h:=3844608) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=256)
      (by decide) (l:=3844608) (h:=4194304) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_2))
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=256)
      (by decide) (l:=4194304) (h:=4543744) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=256)
      (by decide) (l:=4543744) (h:=4893184) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_4))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=256)
      (by decide) (l:=4893184) (h:=5242880) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=256)
      (by decide) (l:=5242880) (h:=5592320) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=256)
      (by decide) (l:=5592320) (h:=5941760) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_7))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=256)
      (by decide) (l:=5941760) (h:=6291456) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_8))))))

theorem wide4 : Bands.Band plus4 minus4 fees4 0 3145728 6291456 :=
  strip4

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s53Floor
