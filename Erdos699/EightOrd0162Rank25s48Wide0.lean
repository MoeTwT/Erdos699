module

public import Erdos699.EightOrd0162Rank25s48Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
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
      (Bands.reduced minus4 plus4 0 0) 815653157 46694655967028 3600000 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 54 18 16384 17873 815653157 46694655967028 36 3600000 = true := by
  decide +kernel

private theorem band0_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 18 17873 19362 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band0_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 18 19362 20852 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band0_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 18 20852 22341 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band0_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 18 22341 23831 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band0_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 18 23831 25320 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band0_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 18 25320 26810 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band0_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 55 18 26810 28299 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band0_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 18 28299 29789 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band0_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 18 29789 31278 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band0_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 18 31278 32768 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem strip0 : Bands.Band plus4 minus4 fees4 0 294912 589824 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17873) (u:=18)
      (by decide) (l:=294912) (h:=321714) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_0))
      (Bands.prune (j:=0) (k:=0) (s:=17873) (t:=19362) (u:=18)
      (by decide) (l:=321714) (h:=348516) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19362) (t:=20852) (u:=18)
      (by decide) (l:=348516) (h:=375336) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20852) (t:=22341) (u:=18)
      (by decide) (l:=375336) (h:=402138) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_3))
      (Bands.prune (j:=0) (k:=0) (s:=22341) (t:=23831) (u:=18)
      (by decide) (l:=402138) (h:=428958) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23831) (t:=25320) (u:=18)
      (by decide) (l:=428958) (h:=455760) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_5))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=25320) (t:=26810) (u:=18)
      (by decide) (l:=455760) (h:=482580) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_6))
      (Bands.prune (j:=0) (k:=0) (s:=26810) (t:=28299) (u:=18)
      (by decide) (l:=482580) (h:=509382) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_7))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28299) (t:=29789) (u:=18)
      (by decide) (l:=509382) (h:=536202) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_8))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=29789) (t:=31278) (u:=18)
      (by decide) (l:=536202) (h:=563004) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_9))
      (Bands.prune (j:=0) (k:=0) (s:=31278) (t:=32768) (u:=18)
      (by decide) (l:=563004) (h:=589824) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced0 band0_10))))))

theorem wide0 : Bands.Band plus4 minus4 fees4 0 294912 589824 :=
  strip0

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
