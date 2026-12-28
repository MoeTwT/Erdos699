module

public import Erdos699.EightNext25Rank23hWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate22x :
    Bands.exactRates (plus4.take 22) = true := by
  decide +kernel

private theorem minus4Rate49x :
    Bands.exactRates (minus4.take 49) = true := by
  decide +kernel

private theorem reduced13 :
    Fast6.ready (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) 608277053 36817150029620 3586198 = true := by
  decide +kernel

private theorem band13_0 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 63 1024 43008 44441 608277053 36817150029620 38 3586198 = true := by
  decide +kernel

private theorem band13_1 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 63 1024 44441 45875 608277053 36817150029620 38 3586198 = true := by
  decide +kernel

private theorem band13_2 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 63 1024 45875 47308 608277053 36817150029620 38 3586198 = true := by
  decide +kernel

private theorem band13_3 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 63 1024 47308 48742 608277053 36817150029620 38 3586198 = true := by
  decide +kernel

private theorem band13_4 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 63 1024 48742 50176 608277053 36817150029620 38 3586198 = true := by
  decide +kernel

private theorem band13_5 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 63 1024 50176 51609 608277053 36817150029620 38 3586198 = true := by
  decide +kernel

private theorem band13_6 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 63 1024 51609 53043 608277053 36817150029620 38 3586198 = true := by
  decide +kernel

private theorem band13_7 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 63 1024 53043 54476 608277053 36817150029620 38 3586198 = true := by
  decide +kernel

private theorem band13_8 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 63 1024 54476 55910 608277053 36817150029620 38 3586198 = true := by
  decide +kernel

private theorem band13_9 :
    Fast6.band (Bands.reduced plus4 minus4 22 49)
      (Bands.reduced minus4 plus4 49 22) fees4
      ((minus4.take 49).map Term.w).sum 63 1024 55910 57344 608277053 36817150029620 38 3586198 = true := by
  decide +kernel

private theorem strip13 : Bands.Band plus4 minus4 fees4 0 44040192 58720256 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=22) (k:=49) (s:=43008) (t:=44441) (u:=1024)
      (by decide) (l:=44040192) (h:=45507584) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced13 band13_0))
      (Bands.prune (j:=22) (k:=49) (s:=44441) (t:=45875) (u:=1024)
      (by decide) (l:=45507584) (h:=46976000) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced13 band13_1)))
      (Bands.join
      (Bands.prune (j:=22) (k:=49) (s:=45875) (t:=47308) (u:=1024)
      (by decide) (l:=46976000) (h:=48443392) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced13 band13_2))
      (Bands.join
      (Bands.prune (j:=22) (k:=49) (s:=47308) (t:=48742) (u:=1024)
      (by decide) (l:=48443392) (h:=49911808) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced13 band13_3))
      (Bands.prune (j:=22) (k:=49) (s:=48742) (t:=50176) (u:=1024)
      (by decide) (l:=49911808) (h:=51380224) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced13 band13_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=22) (k:=49) (s:=50176) (t:=51609) (u:=1024)
      (by decide) (l:=51380224) (h:=52847616) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced13 band13_5))
      (Bands.prune (j:=22) (k:=49) (s:=51609) (t:=53043) (u:=1024)
      (by decide) (l:=52847616) (h:=54316032) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced13 band13_6)))
      (Bands.join
      (Bands.prune (j:=22) (k:=49) (s:=53043) (t:=54476) (u:=1024)
      (by decide) (l:=54316032) (h:=55783424) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced13 band13_7))
      (Bands.join
      (Bands.prune (j:=22) (k:=49) (s:=54476) (t:=55910) (u:=1024)
      (by decide) (l:=55783424) (h:=57251840) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced13 band13_8))
      (Bands.prune (j:=22) (k:=49) (s:=55910) (t:=57344) (u:=1024)
      (by decide) (l:=57251840) (h:=58720256) rfl rfl plus4Rate22x minus4Rate49x
      (Fast6.endpoints reduced13 band13_9))))))

theorem wide13 : Bands.Band plus4 minus4 fees4 0 44040192 58720256 :=
  strip13

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
