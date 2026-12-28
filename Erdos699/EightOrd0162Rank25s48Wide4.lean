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

private theorem reduced4 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 815653157 46694655967028 3600000 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 288 16384 17873 815653157 46694655967028 36 3600000 = true := by
  decide +kernel

private theorem band4_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 288 17873 19362 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band4_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 288 19362 20852 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band4_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 288 20852 22341 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band4_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 288 22341 23831 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band4_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 288 23831 25320 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band4_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 288 25320 26810 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band4_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 288 26810 28299 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band4_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 288 28299 29789 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band4_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 288 29789 31278 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem band4_10 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 288 31278 32768 815653157 46694655967028 37 3600000 = true := by
  decide +kernel

private theorem strip4 : Bands.Band plus4 minus4 fees4 0 4718592 9437184 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=16384) (t:=17873) (u:=288)
      (by decide) (l:=4718592) (h:=5147424) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_0))
      (Bands.prune (j:=0) (k:=0) (s:=17873) (t:=19362) (u:=288)
      (by decide) (l:=5147424) (h:=5576256) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=19362) (t:=20852) (u:=288)
      (by decide) (l:=5576256) (h:=6005376) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=20852) (t:=22341) (u:=288)
      (by decide) (l:=6005376) (h:=6434208) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_3))
      (Bands.prune (j:=0) (k:=0) (s:=22341) (t:=23831) (u:=288)
      (by decide) (l:=6434208) (h:=6863328) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=23831) (t:=25320) (u:=288)
      (by decide) (l:=6863328) (h:=7292160) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_5))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=25320) (t:=26810) (u:=288)
      (by decide) (l:=7292160) (h:=7721280) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_6))
      (Bands.prune (j:=0) (k:=0) (s:=26810) (t:=28299) (u:=288)
      (by decide) (l:=7721280) (h:=8150112) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_7))))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28299) (t:=29789) (u:=288)
      (by decide) (l:=8150112) (h:=8579232) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_8))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=29789) (t:=31278) (u:=288)
      (by decide) (l:=8579232) (h:=9008064) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_9))
      (Bands.prune (j:=0) (k:=0) (s:=31278) (t:=32768) (u:=288)
      (by decide) (l:=9008064) (h:=9437184) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced4 band4_10))))))

theorem wide4 : Bands.Band plus4 minus4 fees4 0 4718592 9437184 :=
  strip4

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
