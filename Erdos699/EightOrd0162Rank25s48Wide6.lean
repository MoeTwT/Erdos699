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

private theorem plus4Rate11x :
    Bands.exactRates (plus4.take 11) = true := by
  decide +kernel

private theorem minus4Rate21x :
    Bands.exactRates (minus4.take 21) = true := by
  decide +kernel

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 11 21)
      (Bands.reduced minus4 plus4 21 11) 685521437 46594662064879 3600000 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 11 21)
      (Bands.reduced minus4 plus4 21 11) fees4
      ((minus4.take 21).map Term.w).sum 60 1152 16384 17873 685521437 46594662064879 36 3600000 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 11 21)
      (Bands.reduced minus4 plus4 21 11) fees4
      ((minus4.take 21).map Term.w).sum 61 1152 17873 19362 685521437 46594662064879 37 3600000 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 11 21)
      (Bands.reduced minus4 plus4 21 11) fees4
      ((minus4.take 21).map Term.w).sum 61 1152 19362 20852 685521437 46594662064879 37 3600000 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 11 21)
      (Bands.reduced minus4 plus4 21 11) fees4
      ((minus4.take 21).map Term.w).sum 61 1152 20852 22341 685521437 46594662064879 37 3600000 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 11 21)
      (Bands.reduced minus4 plus4 21 11) fees4
      ((minus4.take 21).map Term.w).sum 61 1152 22341 23831 685521437 46594662064879 37 3600000 = true := by
  decide +kernel

private theorem band6_5 :
    Fast6.band (Bands.reduced plus4 minus4 11 21)
      (Bands.reduced minus4 plus4 21 11) fees4
      ((minus4.take 21).map Term.w).sum 61 1152 23831 25320 685521437 46594662064879 37 3600000 = true := by
  decide +kernel

private theorem band6_6 :
    Fast6.band (Bands.reduced plus4 minus4 11 21)
      (Bands.reduced minus4 plus4 21 11) fees4
      ((minus4.take 21).map Term.w).sum 61 1152 25320 26810 685521437 46594662064879 37 3600000 = true := by
  decide +kernel

private theorem band6_7 :
    Fast6.band (Bands.reduced plus4 minus4 11 21)
      (Bands.reduced minus4 plus4 21 11) fees4
      ((minus4.take 21).map Term.w).sum 61 1152 26810 28299 685521437 46594662064879 37 3600000 = true := by
  decide +kernel

private theorem band6_8 :
    Fast6.band (Bands.reduced plus4 minus4 11 21)
      (Bands.reduced minus4 plus4 21 11) fees4
      ((minus4.take 21).map Term.w).sum 62 1152 28299 29789 685521437 46594662064879 37 3600000 = true := by
  decide +kernel

private theorem band6_9 :
    Fast6.band (Bands.reduced plus4 minus4 11 21)
      (Bands.reduced minus4 plus4 21 11) fees4
      ((minus4.take 21).map Term.w).sum 62 1152 29789 31278 685521437 46594662064879 37 3600000 = true := by
  decide +kernel

private theorem band6_10 :
    Fast6.band (Bands.reduced plus4 minus4 11 21)
      (Bands.reduced minus4 plus4 21 11) fees4
      ((minus4.take 21).map Term.w).sum 62 1152 31278 32768 685521437 46594662064879 37 3600000 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 18874368 37748736 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=11) (k:=21) (s:=16384) (t:=17873) (u:=1152)
      (by decide) (l:=18874368) (h:=20589696) rfl rfl plus4Rate11x minus4Rate21x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.prune (j:=11) (k:=21) (s:=17873) (t:=19362) (u:=1152)
      (by decide) (l:=20589696) (h:=22305024) rfl rfl plus4Rate11x minus4Rate21x
      (Fast6.endpoints reduced6 band6_1)))
      (Bands.join
      (Bands.prune (j:=11) (k:=21) (s:=19362) (t:=20852) (u:=1152)
      (by decide) (l:=22305024) (h:=24021504) rfl rfl plus4Rate11x minus4Rate21x
      (Fast6.endpoints reduced6 band6_2))
      (Bands.join
      (Bands.prune (j:=11) (k:=21) (s:=20852) (t:=22341) (u:=1152)
      (by decide) (l:=24021504) (h:=25736832) rfl rfl plus4Rate11x minus4Rate21x
      (Fast6.endpoints reduced6 band6_3))
      (Bands.prune (j:=11) (k:=21) (s:=22341) (t:=23831) (u:=1152)
      (by decide) (l:=25736832) (h:=27453312) rfl rfl plus4Rate11x minus4Rate21x
      (Fast6.endpoints reduced6 band6_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=11) (k:=21) (s:=23831) (t:=25320) (u:=1152)
      (by decide) (l:=27453312) (h:=29168640) rfl rfl plus4Rate11x minus4Rate21x
      (Fast6.endpoints reduced6 band6_5))
      (Bands.join
      (Bands.prune (j:=11) (k:=21) (s:=25320) (t:=26810) (u:=1152)
      (by decide) (l:=29168640) (h:=30885120) rfl rfl plus4Rate11x minus4Rate21x
      (Fast6.endpoints reduced6 band6_6))
      (Bands.prune (j:=11) (k:=21) (s:=26810) (t:=28299) (u:=1152)
      (by decide) (l:=30885120) (h:=32600448) rfl rfl plus4Rate11x minus4Rate21x
      (Fast6.endpoints reduced6 band6_7))))
      (Bands.join
      (Bands.prune (j:=11) (k:=21) (s:=28299) (t:=29789) (u:=1152)
      (by decide) (l:=32600448) (h:=34316928) rfl rfl plus4Rate11x minus4Rate21x
      (Fast6.endpoints reduced6 band6_8))
      (Bands.join
      (Bands.prune (j:=11) (k:=21) (s:=29789) (t:=31278) (u:=1152)
      (by decide) (l:=34316928) (h:=36032256) rfl rfl plus4Rate11x minus4Rate21x
      (Fast6.endpoints reduced6 band6_9))
      (Bands.prune (j:=11) (k:=21) (s:=31278) (t:=32768) (u:=1152)
      (by decide) (l:=36032256) (h:=37748736) rfl rfl plus4Rate11x minus4Rate21x
      (Fast6.endpoints reduced6 band6_10))))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 18874368 37748736 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
