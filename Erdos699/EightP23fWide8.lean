module

public import Erdos699.EightP23fWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate98x :
    Bands.exactRates (plus4.take 98) = true := by
  decide +kernel

private theorem minus4Rate171x :
    Bands.exactRates (minus4.take 171) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 98 171)
      (Bands.reduced minus4 plus4 171 98) 734726371 20717684207612 1176000 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 98 171)
      (Bands.reduced minus4 plus4 171 98) fees4
      ((minus4.take 171).map Term.w).sum 59 1280 15360 16756 734726371 20717684207612 35 1176000 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 98 171)
      (Bands.reduced minus4 plus4 171 98) fees4
      ((minus4.take 171).map Term.w).sum 59 1280 16756 18152 734726371 20717684207612 35 1176000 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 98 171)
      (Bands.reduced minus4 plus4 171 98) fees4
      ((minus4.take 171).map Term.w).sum 59 1280 18152 19549 734726371 20717684207612 35 1176000 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 98 171)
      (Bands.reduced minus4 plus4 171 98) fees4
      ((minus4.take 171).map Term.w).sum 59 1280 19549 20945 734726371 20717684207612 35 1176000 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 98 171)
      (Bands.reduced minus4 plus4 171 98) fees4
      ((minus4.take 171).map Term.w).sum 59 1280 20945 22341 734726371 20717684207612 35 1176000 = true := by
  decide +kernel

private theorem band8_5 :
    Fast6.band (Bands.reduced plus4 minus4 98 171)
      (Bands.reduced minus4 plus4 171 98) fees4
      ((minus4.take 171).map Term.w).sum 59 1280 22341 23738 734726371 20717684207612 35 1176000 = true := by
  decide +kernel

private theorem band8_6 :
    Fast6.band (Bands.reduced plus4 minus4 98 171)
      (Bands.reduced minus4 plus4 171 98) fees4
      ((minus4.take 171).map Term.w).sum 59 1280 23738 25134 734726371 20717684207612 35 1176000 = true := by
  decide +kernel

private theorem band8_7 :
    Fast6.band (Bands.reduced plus4 minus4 98 171)
      (Bands.reduced minus4 plus4 171 98) fees4
      ((minus4.take 171).map Term.w).sum 60 1280 25134 26530 734726371 20717684207612 35 1176000 = true := by
  decide +kernel

private theorem band8_8 :
    Fast6.band (Bands.reduced plus4 minus4 98 171)
      (Bands.reduced minus4 plus4 171 98) fees4
      ((minus4.take 171).map Term.w).sum 60 1280 26530 27927 734726371 20717684207612 35 1176000 = true := by
  decide +kernel

private theorem band8_9 :
    Fast6.band (Bands.reduced plus4 minus4 98 171)
      (Bands.reduced minus4 plus4 171 98) fees4
      ((minus4.take 171).map Term.w).sum 61 1280 27927 29323 734726371 20717684207612 36 1176000 = true := by
  decide +kernel

private theorem band8_10 :
    Fast6.band (Bands.reduced plus4 minus4 98 171)
      (Bands.reduced minus4 plus4 171 98) fees4
      ((minus4.take 171).map Term.w).sum 61 1280 29323 30720 734726371 20717684207612 36 1176000 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 19660800 39321600 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=98) (k:=171) (s:=15360) (t:=16756) (u:=1280)
      (by decide) (l:=19660800) (h:=21447680) rfl rfl plus4Rate98x minus4Rate171x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.prune (j:=98) (k:=171) (s:=16756) (t:=18152) (u:=1280)
      (by decide) (l:=21447680) (h:=23234560) rfl rfl plus4Rate98x minus4Rate171x
      (Fast6.endpoints reduced8 band8_1)))
      (Bands.join
      (Bands.prune (j:=98) (k:=171) (s:=18152) (t:=19549) (u:=1280)
      (by decide) (l:=23234560) (h:=25022720) rfl rfl plus4Rate98x minus4Rate171x
      (Fast6.endpoints reduced8 band8_2))
      (Bands.join
      (Bands.prune (j:=98) (k:=171) (s:=19549) (t:=20945) (u:=1280)
      (by decide) (l:=25022720) (h:=26809600) rfl rfl plus4Rate98x minus4Rate171x
      (Fast6.endpoints reduced8 band8_3))
      (Bands.prune (j:=98) (k:=171) (s:=20945) (t:=22341) (u:=1280)
      (by decide) (l:=26809600) (h:=28596480) rfl rfl plus4Rate98x minus4Rate171x
      (Fast6.endpoints reduced8 band8_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=98) (k:=171) (s:=22341) (t:=23738) (u:=1280)
      (by decide) (l:=28596480) (h:=30384640) rfl rfl plus4Rate98x minus4Rate171x
      (Fast6.endpoints reduced8 band8_5))
      (Bands.join
      (Bands.prune (j:=98) (k:=171) (s:=23738) (t:=25134) (u:=1280)
      (by decide) (l:=30384640) (h:=32171520) rfl rfl plus4Rate98x minus4Rate171x
      (Fast6.endpoints reduced8 band8_6))
      (Bands.prune (j:=98) (k:=171) (s:=25134) (t:=26530) (u:=1280)
      (by decide) (l:=32171520) (h:=33958400) rfl rfl plus4Rate98x minus4Rate171x
      (Fast6.endpoints reduced8 band8_7))))
      (Bands.join
      (Bands.prune (j:=98) (k:=171) (s:=26530) (t:=27927) (u:=1280)
      (by decide) (l:=33958400) (h:=35746560) rfl rfl plus4Rate98x minus4Rate171x
      (Fast6.endpoints reduced8 band8_8))
      (Bands.join
      (Bands.prune (j:=98) (k:=171) (s:=27927) (t:=29323) (u:=1280)
      (by decide) (l:=35746560) (h:=37533440) rfl rfl plus4Rate98x minus4Rate171x
      (Fast6.endpoints reduced8 band8_9))
      (Bands.prune (j:=98) (k:=171) (s:=29323) (t:=30720) (u:=1280)
      (by decide) (l:=37533440) (h:=39321600) rfl rfl plus4Rate98x minus4Rate171x
      (Fast6.endpoints reduced8 band8_10))))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 19660800 39321600 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.P23fFloor
