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

private theorem reduced2 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 815653157 46694655967028 3600000 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 56 72 16384 17873 815653157 46694655967028 36 3600000 = true := by
  decide +kernel

private theorem band2_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 72 17873 19362 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band2_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 72 19362 20852 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band2_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 72 20852 22341 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band2_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 72 22341 23831 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band2_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 72 23831 25320 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band2_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 72 25320 26810 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band2_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 72 26810 28299 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band2_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 72 28299 29789 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band2_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 72 29789 31278 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band2_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 72 31278 32768 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem strip2 : Bands.Band plus4 minus4 fees4 0 1179648 2359296 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17873) (u:=72)
      (by decide) (l:=1179648) (h:=1286856) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_0))
      (Bands.prune (j:=0) (k:=0) (s:=17873) (t:=19362) (u:=72)
      (by decide) (l:=1286856) (h:=1394064) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19362) (t:=20852) (u:=72)
      (by decide) (l:=1394064) (h:=1501344) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20852) (t:=22341) (u:=72)
      (by decide) (l:=1501344) (h:=1608552) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_3))
      (Bands.prune (j:=0) (k:=0) (s:=22341) (t:=23831) (u:=72)
      (by decide) (l:=1608552) (h:=1715832) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23831) (t:=25320) (u:=72)
      (by decide) (l:=1715832) (h:=1823040) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_5))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=25320) (t:=26810) (u:=72)
      (by decide) (l:=1823040) (h:=1930320) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_6))
      (Bands.prune (j:=0) (k:=0) (s:=26810) (t:=28299) (u:=72)
      (by decide) (l:=1930320) (h:=2037528) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_7))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28299) (t:=29789) (u:=72)
      (by decide) (l:=2037528) (h:=2144808) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_8))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=29789) (t:=31278) (u:=72)
      (by decide) (l:=2144808) (h:=2252016) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_9))
      (Bands.prune (j:=0) (k:=0) (s:=31278) (t:=32768) (u:=72)
      (by decide) (l:=2252016) (h:=2359296) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced2 band2_10))))))

theorem wide2 : Bands.Band plus4 minus4 fees4 0 1179648 2359296 :=
  strip2

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
