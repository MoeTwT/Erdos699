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

private theorem reduced3 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 815653157 46694655967028 3600000 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 144 16384 17873 815653157 46694655967028 36 3600000 = true := by
  decide +kernel

private theorem band3_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 144 17873 19362 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band3_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 144 19362 20852 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band3_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 144 20852 22341 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band3_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 144 22341 23831 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band3_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 144 23831 25320 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band3_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 144 25320 26810 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band3_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 144 26810 28299 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band3_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 144 28299 29789 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band3_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 144 29789 31278 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band3_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 144 31278 32768 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem strip3 : Bands.Band plus4 minus4 fees4 0 2359296 4718592 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17873) (u:=144)
      (by decide) (l:=2359296) (h:=2573712) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_0))
      (Bands.prune (j:=0) (k:=0) (s:=17873) (t:=19362) (u:=144)
      (by decide) (l:=2573712) (h:=2788128) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19362) (t:=20852) (u:=144)
      (by decide) (l:=2788128) (h:=3002688) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20852) (t:=22341) (u:=144)
      (by decide) (l:=3002688) (h:=3217104) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_3))
      (Bands.prune (j:=0) (k:=0) (s:=22341) (t:=23831) (u:=144)
      (by decide) (l:=3217104) (h:=3431664) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23831) (t:=25320) (u:=144)
      (by decide) (l:=3431664) (h:=3646080) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_5))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=25320) (t:=26810) (u:=144)
      (by decide) (l:=3646080) (h:=3860640) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_6))
      (Bands.prune (j:=0) (k:=0) (s:=26810) (t:=28299) (u:=144)
      (by decide) (l:=3860640) (h:=4075056) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_7))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28299) (t:=29789) (u:=144)
      (by decide) (l:=4075056) (h:=4289616) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_8))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=29789) (t:=31278) (u:=144)
      (by decide) (l:=4289616) (h:=4504032) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_9))
      (Bands.prune (j:=0) (k:=0) (s:=31278) (t:=32768) (u:=144)
      (by decide) (l:=4504032) (h:=4718592) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_10))))))

theorem wide3 : Bands.Band plus4 minus4 fees4 0 2359296 4718592 :=
  strip3

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
