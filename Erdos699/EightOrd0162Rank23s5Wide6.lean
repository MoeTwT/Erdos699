module

public import Erdos699.EightOrd0162Rank23s5Weights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate24x :
    Bands.exactRates (plus4.take 24) = true := by
  decide +kernel

private theorem minus4Rate53x :
    Bands.exactRates (minus4.take 53) = true := by
  decide +kernel

private theorem reduced6 :
    Fast6.ready (Bands.reduced plus4 minus4 24 53)
      (Bands.reduced minus4 plus4 53 24) 624662675 35919573680511 3600000 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced plus4 minus4 24 53)
      (Bands.reduced minus4 plus4 53 24) fees4
      ((minus4.take 53).map Term.w).sum 61 1024 20480 21942 624662675 35919573680511 37 3600000 = true := by
  decide +kernel

private theorem band6_1 :
    Fast6.band (Bands.reduced plus4 minus4 24 53)
      (Bands.reduced minus4 plus4 53 24) fees4
      ((minus4.take 53).map Term.w).sum 61 1024 21942 23405 624662675 35919573680511 37 3600000 = true := by
  decide +kernel

private theorem band6_2 :
    Fast6.band (Bands.reduced plus4 minus4 24 53)
      (Bands.reduced minus4 plus4 53 24) fees4
      ((minus4.take 53).map Term.w).sum 61 1024 23405 24868 624662675 35919573680511 37 3600000 = true := by
  decide +kernel

private theorem band6_3 :
    Fast6.band (Bands.reduced plus4 minus4 24 53)
      (Bands.reduced minus4 plus4 53 24) fees4
      ((minus4.take 53).map Term.w).sum 61 1024 24868 26331 624662675 35919573680511 37 3600000 = true := by
  decide +kernel

private theorem band6_4 :
    Fast6.band (Bands.reduced plus4 minus4 24 53)
      (Bands.reduced minus4 plus4 53 24) fees4
      ((minus4.take 53).map Term.w).sum 61 1024 26331 27794 624662675 35919573680511 37 3600000 = true := by
  decide +kernel

private theorem band6_5 :
    Fast6.band (Bands.reduced plus4 minus4 24 53)
      (Bands.reduced minus4 plus4 53 24) fees4
      ((minus4.take 53).map Term.w).sum 61 1024 27794 29257 624662675 35919573680511 37 3600000 = true := by
  decide +kernel

private theorem band6_6 :
    Fast6.band (Bands.reduced plus4 minus4 24 53)
      (Bands.reduced minus4 plus4 53 24) fees4
      ((minus4.take 53).map Term.w).sum 61 1024 29257 30720 624662675 35919573680511 37 3600000 = true := by
  decide +kernel

private theorem band6_7 :
    Fast6.band (Bands.reduced plus4 minus4 24 53)
      (Bands.reduced minus4 plus4 53 24) fees4
      ((minus4.take 53).map Term.w).sum 61 1024 30720 32182 624662675 35919573680511 37 3600000 = true := by
  decide +kernel

private theorem band6_8 :
    Fast6.band (Bands.reduced plus4 minus4 24 53)
      (Bands.reduced minus4 plus4 53 24) fees4
      ((minus4.take 53).map Term.w).sum 62 1024 32182 33645 624662675 35919573680511 37 3600000 = true := by
  decide +kernel

private theorem band6_9 :
    Fast6.band (Bands.reduced plus4 minus4 24 53)
      (Bands.reduced minus4 plus4 53 24) fees4
      ((minus4.take 53).map Term.w).sum 62 1024 33645 35108 624662675 35919573680511 37 3600000 = true := by
  decide +kernel

private theorem band6_10 :
    Fast6.band (Bands.reduced plus4 minus4 24 53)
      (Bands.reduced minus4 plus4 53 24) fees4
      ((minus4.take 53).map Term.w).sum 62 1024 35108 36571 624662675 35919573680511 37 3600000 = true := by
  decide +kernel

private theorem band6_11 :
    Fast6.band (Bands.reduced plus4 minus4 24 53)
      (Bands.reduced minus4 plus4 53 24) fees4
      ((minus4.take 53).map Term.w).sum 62 1024 36571 38034 624662675 35919573680511 37 3600000 = true := by
  decide +kernel

private theorem band6_12 :
    Fast6.band (Bands.reduced plus4 minus4 24 53)
      (Bands.reduced minus4 plus4 53 24) fees4
      ((minus4.take 53).map Term.w).sum 63 1024 38034 39497 624662675 35919573680511 38 3600000 = true := by
  decide +kernel

private theorem band6_13 :
    Fast6.band (Bands.reduced plus4 minus4 24 53)
      (Bands.reduced minus4 plus4 53 24) fees4
      ((minus4.take 53).map Term.w).sum 63 1024 39497 40960 624662675 35919573680511 38 3600000 = true := by
  decide +kernel

private theorem strip6 : Bands.Band plus4 minus4 fees4 0 20971520 41943040 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=24) (k:=53) (s:=20480) (t:=21942) (u:=1024)
      (by decide) (l:=20971520) (h:=22468608) rfl rfl plus4Rate24x minus4Rate53x
      (Fast6.endpoints reduced6 band6_0))
      (Bands.join
      (Bands.prune (j:=24) (k:=53) (s:=21942) (t:=23405) (u:=1024)
      (by decide) (l:=22468608) (h:=23966720) rfl rfl plus4Rate24x minus4Rate53x
      (Fast6.endpoints reduced6 band6_1))
      (Bands.prune (j:=24) (k:=53) (s:=23405) (t:=24868) (u:=1024)
      (by decide) (l:=23966720) (h:=25464832) rfl rfl plus4Rate24x minus4Rate53x
      (Fast6.endpoints reduced6 band6_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=24) (k:=53) (s:=24868) (t:=26331) (u:=1024)
      (by decide) (l:=25464832) (h:=26962944) rfl rfl plus4Rate24x minus4Rate53x
      (Fast6.endpoints reduced6 band6_3))
      (Bands.prune (j:=24) (k:=53) (s:=26331) (t:=27794) (u:=1024)
      (by decide) (l:=26962944) (h:=28461056) rfl rfl plus4Rate24x minus4Rate53x
      (Fast6.endpoints reduced6 band6_4)))
      (Bands.join
      (Bands.prune (j:=24) (k:=53) (s:=27794) (t:=29257) (u:=1024)
      (by decide) (l:=28461056) (h:=29959168) rfl rfl plus4Rate24x minus4Rate53x
      (Fast6.endpoints reduced6 band6_5))
      (Bands.prune (j:=24) (k:=53) (s:=29257) (t:=30720) (u:=1024)
      (by decide) (l:=29959168) (h:=31457280) rfl rfl plus4Rate24x minus4Rate53x
      (Fast6.endpoints reduced6 band6_6)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=24) (k:=53) (s:=30720) (t:=32182) (u:=1024)
      (by decide) (l:=31457280) (h:=32954368) rfl rfl plus4Rate24x minus4Rate53x
      (Fast6.endpoints reduced6 band6_7))
      (Bands.join
      (Bands.prune (j:=24) (k:=53) (s:=32182) (t:=33645) (u:=1024)
      (by decide) (l:=32954368) (h:=34452480) rfl rfl plus4Rate24x minus4Rate53x
      (Fast6.endpoints reduced6 band6_8))
      (Bands.prune (j:=24) (k:=53) (s:=33645) (t:=35108) (u:=1024)
      (by decide) (l:=34452480) (h:=35950592) rfl rfl plus4Rate24x minus4Rate53x
      (Fast6.endpoints reduced6 band6_9))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=24) (k:=53) (s:=35108) (t:=36571) (u:=1024)
      (by decide) (l:=35950592) (h:=37448704) rfl rfl plus4Rate24x minus4Rate53x
      (Fast6.endpoints reduced6 band6_10))
      (Bands.prune (j:=24) (k:=53) (s:=36571) (t:=38034) (u:=1024)
      (by decide) (l:=37448704) (h:=38946816) rfl rfl plus4Rate24x minus4Rate53x
      (Fast6.endpoints reduced6 band6_11)))
      (Bands.join
      (Bands.prune (j:=24) (k:=53) (s:=38034) (t:=39497) (u:=1024)
      (by decide) (l:=38946816) (h:=40444928) rfl rfl plus4Rate24x minus4Rate53x
      (Fast6.endpoints reduced6 band6_12))
      (Bands.prune (j:=24) (k:=53) (s:=39497) (t:=40960) (u:=1024)
      (by decide) (l:=40444928) (h:=41943040) rfl rfl plus4Rate24x minus4Rate53x
      (Fast6.endpoints reduced6 band6_13))))))

theorem wide6 : Bands.Band plus4 minus4 fees4 0 20971520 41943040 :=
  strip6

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank23s5Floor
