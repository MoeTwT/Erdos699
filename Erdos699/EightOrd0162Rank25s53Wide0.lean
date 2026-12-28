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

private theorem reduced0 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 682241750 26936655050720 1176000 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 51 16 12288 13653 682241750 26936655050720 34 1176000 = true := by
  decide +kernel

private theorem band0_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 52 16 13653 15018 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band0_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 16 15018 16384 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band0_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 16 16384 17749 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band0_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 16 17749 19114 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band0_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 16 19114 20480 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band0_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 16 20480 21845 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band0_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 16 21845 23210 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem band0_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 53 16 23210 24576 682241750 26936655050720 35 1176000 = true := by
  decide +kernel

private theorem strip0 : Bands.Band plus4 minus4 fees4 0 196608 393216 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=12288) (t:=13653) (u:=16)
      (by decide) (l:=196608) (h:=218448) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_0))
      (Bands.prune (j:=0) (k:=0) (s:=13653) (t:=15018) (u:=16)
      (by decide) (l:=218448) (h:=240288) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=15018) (t:=16384) (u:=16)
      (by decide) (l:=240288) (h:=262144) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_2))
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17749) (u:=16)
      (by decide) (l:=262144) (h:=283984) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=17749) (t:=19114) (u:=16)
      (by decide) (l:=283984) (h:=305824) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_4))
      (Bands.prune (j:=0) (k:=0) (s:=19114) (t:=20480) (u:=16)
      (by decide) (l:=305824) (h:=327680) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_5)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20480) (t:=21845) (u:=16)
      (by decide) (l:=327680) (h:=349520) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_6))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=21845) (t:=23210) (u:=16)
      (by decide) (l:=349520) (h:=371360) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_7))
      (Bands.prune (j:=0) (k:=0) (s:=23210) (t:=24576) (u:=16)
      (by decide) (l:=371360) (h:=393216) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_8))))))

theorem wide0 : Bands.Band plus4 minus4 fees4 0 196608 393216 :=
  strip0

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s53Floor
