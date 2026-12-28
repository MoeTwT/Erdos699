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

private theorem reduced5 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 815653157 46694655967028 3600000 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 576 16384 17873 815653157 46694655967028 36 3600000 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 576 17873 19362 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band5_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 576 19362 20852 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band5_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 576 20852 22341 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band5_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 576 22341 23831 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band5_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 576 23831 25320 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band5_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 576 25320 26810 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band5_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 576 26810 28299 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band5_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 576 28299 29789 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band5_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 576 29789 31278 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band5_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 576 31278 32768 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 9437184 18874368 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17873) (u:=576)
      (by decide) (l:=9437184) (h:=10294848) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_0))
      (Bands.prune (j:=0) (k:=0) (s:=17873) (t:=19362) (u:=576)
      (by decide) (l:=10294848) (h:=11152512) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19362) (t:=20852) (u:=576)
      (by decide) (l:=11152512) (h:=12010752) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20852) (t:=22341) (u:=576)
      (by decide) (l:=12010752) (h:=12868416) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_3))
      (Bands.prune (j:=0) (k:=0) (s:=22341) (t:=23831) (u:=576)
      (by decide) (l:=12868416) (h:=13726656) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23831) (t:=25320) (u:=576)
      (by decide) (l:=13726656) (h:=14584320) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_5))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=25320) (t:=26810) (u:=576)
      (by decide) (l:=14584320) (h:=15442560) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_6))
      (Bands.prune (j:=0) (k:=0) (s:=26810) (t:=28299) (u:=576)
      (by decide) (l:=15442560) (h:=16300224) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_7))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28299) (t:=29789) (u:=576)
      (by decide) (l:=16300224) (h:=17158464) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_8))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=29789) (t:=31278) (u:=576)
      (by decide) (l:=17158464) (h:=18016128) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_9))
      (Bands.prune (j:=0) (k:=0) (s:=31278) (t:=32768) (u:=576)
      (by decide) (l:=18016128) (h:=18874368) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_10))))))

theorem wide5 : Bands.Band plus4 minus4 fees4 0 9437184 18874368 :=
  strip5

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
