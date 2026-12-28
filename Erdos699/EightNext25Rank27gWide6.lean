module

public import Erdos699.EightNext25Rank27gWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate69x :
    Bands.exactRates (plus4.take 69) = true := by
  decide +kernel

private theorem minus4Rate155x :
    Bands.exactRates (minus4.take 155) = true := by
  decide +kernel

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 69 155)
      (Bands.reduced minus4 plus4 155 69) 391207155 21930586565368 2560000 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 69 155)
      (Bands.reduced minus4 plus4 155 69) fees4
      ((minus4.take 155).map Term.w).sum 60 1536 12288 13653 391207155 21930586565368 36 2560000 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 69 155)
      (Bands.reduced minus4 plus4 155 69) fees4
      ((minus4.take 155).map Term.w).sum 60 1536 13653 15018 391207155 21930586565368 36 2560000 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 69 155)
      (Bands.reduced minus4 plus4 155 69) fees4
      ((minus4.take 155).map Term.w).sum 60 1536 15018 16384 391207155 21930586565368 36 2560000 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 69 155)
      (Bands.reduced minus4 plus4 155 69) fees4
      ((minus4.take 155).map Term.w).sum 60 1536 16384 17749 391207155 21930586565368 36 2560000 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 69 155)
      (Bands.reduced minus4 plus4 155 69) fees4
      ((minus4.take 155).map Term.w).sum 60 1536 17749 19114 391207155 21930586565368 36 2560000 = true := by
  decide +kernel

private theorem band6_5 :
    Fast6.band (Bands.reduced plus4 minus4 69 155)
      (Bands.reduced minus4 plus4 155 69) fees4
      ((minus4.take 155).map Term.w).sum 60 1536 19114 20480 391207155 21930586565368 36 2560000 = true := by
  decide +kernel

private theorem band6_6 :
    Fast6.band (Bands.reduced plus4 minus4 69 155)
      (Bands.reduced minus4 plus4 155 69) fees4
      ((minus4.take 155).map Term.w).sum 60 1536 20480 21845 391207155 21930586565368 36 2560000 = true := by
  decide +kernel

private theorem band6_7 :
    Fast6.band (Bands.reduced plus4 minus4 69 155)
      (Bands.reduced minus4 plus4 155 69) fees4
      ((minus4.take 155).map Term.w).sum 61 1536 21845 23210 391207155 21930586565368 36 2560000 = true := by
  decide +kernel

private theorem band6_8 :
    Fast6.band (Bands.reduced plus4 minus4 69 155)
      (Bands.reduced minus4 plus4 155 69) fees4
      ((minus4.take 155).map Term.w).sum 61 1536 23210 24576 391207155 21930586565368 36 2560000 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 18874368 37748736 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=69) (k:=155) (s:=12288) (t:=13653) (u:=1536)
      (by decide) (l:=18874368) (h:=20971008) rfl rfl plus4Rate69x minus4Rate155x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.prune (j:=69) (k:=155) (s:=13653) (t:=15018) (u:=1536)
      (by decide) (l:=20971008) (h:=23067648) rfl rfl plus4Rate69x minus4Rate155x
      (Fast6.endpoints reduced6 band6_1)))
      (Bands.join
      (Bands.prune (j:=69) (k:=155) (s:=15018) (t:=16384) (u:=1536)
      (by decide) (l:=23067648) (h:=25165824) rfl rfl plus4Rate69x minus4Rate155x
      (Fast6.endpoints reduced6 band6_2))
      (Bands.prune (j:=69) (k:=155) (s:=16384) (t:=17749) (u:=1536)
      (by decide) (l:=25165824) (h:=27262464) rfl rfl plus4Rate69x minus4Rate155x
      (Fast6.endpoints reduced6 band6_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=69) (k:=155) (s:=17749) (t:=19114) (u:=1536)
      (by decide) (l:=27262464) (h:=29359104) rfl rfl plus4Rate69x minus4Rate155x
      (Fast6.endpoints reduced6 band6_4))
      (Bands.prune (j:=69) (k:=155) (s:=19114) (t:=20480) (u:=1536)
      (by decide) (l:=29359104) (h:=31457280) rfl rfl plus4Rate69x minus4Rate155x
      (Fast6.endpoints reduced6 band6_5)))
      (Bands.join
      (Bands.prune (j:=69) (k:=155) (s:=20480) (t:=21845) (u:=1536)
      (by decide) (l:=31457280) (h:=33553920) rfl rfl plus4Rate69x minus4Rate155x
      (Fast6.endpoints reduced6 band6_6))
      (Bands.join
      (Bands.prune (j:=69) (k:=155) (s:=21845) (t:=23210) (u:=1536)
      (by decide) (l:=33553920) (h:=35650560) rfl rfl plus4Rate69x minus4Rate155x
      (Fast6.endpoints reduced6 band6_7))
      (Bands.prune (j:=69) (k:=155) (s:=23210) (t:=24576) (u:=1536)
      (by decide) (l:=35650560) (h:=37748736) rfl rfl plus4Rate69x minus4Rate155x
      (Fast6.endpoints reduced6 band6_8))))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 18874368 37748736 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27gFloor
