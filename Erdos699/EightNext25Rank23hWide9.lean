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

private theorem plus4Rate0x :
    Bands.exactRates (plus4.take 0) = true := by
  decide +kernel

private theorem minus4Rate0x :
    Bands.exactRates (minus4.take 0) = true := by
  decide +kernel

private theorem reduced9 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 731546706 36917140067140 3586198 = true := by
  decide +kernel

private theorem band9_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 43008 44441 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band9_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 44441 45875 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band9_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 45875 47308 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band9_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 47308 48742 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band9_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 48742 50176 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band9_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 50176 51609 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band9_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 51609 53043 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band9_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 53043 54476 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band9_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 54476 55910 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band9_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 256 55910 57344 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem strip9 : Bands.Band plus4 minus4 fees4 0 11010048 14680064 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=43008) (t:=44441) (u:=256)
      (by decide) (l:=11010048) (h:=11376896) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_0))
      (Bands.prune (j:=0) (k:=0) (s:=44441) (t:=45875) (u:=256)
      (by decide) (l:=11376896) (h:=11744000) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=45875) (t:=47308) (u:=256)
      (by decide) (l:=11744000) (h:=12110848) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=47308) (t:=48742) (u:=256)
      (by decide) (l:=12110848) (h:=12477952) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_3))
      (Bands.prune (j:=0) (k:=0) (s:=48742) (t:=50176) (u:=256)
      (by decide) (l:=12477952) (h:=12845056) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=50176) (t:=51609) (u:=256)
      (by decide) (l:=12845056) (h:=13211904) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_5))
      (Bands.prune (j:=0) (k:=0) (s:=51609) (t:=53043) (u:=256)
      (by decide) (l:=13211904) (h:=13579008) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_6)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=53043) (t:=54476) (u:=256)
      (by decide) (l:=13579008) (h:=13945856) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_7))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=54476) (t:=55910) (u:=256)
      (by decide) (l:=13945856) (h:=14312960) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_8))
      (Bands.prune (j:=0) (k:=0) (s:=55910) (t:=57344) (u:=256)
      (by decide) (l:=14312960) (h:=14680064) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced9 band9_9))))))

theorem wide9 : Bands.Band plus4 minus4 fees4 0 11010048 14680064 :=
  strip9

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
