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

private theorem reduced3 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 731546706 36917140067140 3586198 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 43008 44441 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band3_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 44441 45875 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band3_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 45875 47308 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band3_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 47308 48742 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band3_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 48742 50176 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band3_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 50176 51609 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band3_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 51609 53043 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band3_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 53043 54476 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band3_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 54476 55910 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band3_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 58 32 55910 57344 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem strip3 : Bands.Band plus4 minus4 fees4 0 1376256 1835008 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=43008) (t:=44441) (u:=32)
      (by decide) (l:=1376256) (h:=1422112) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_0))
      (Bands.prune (j:=0) (k:=0) (s:=44441) (t:=45875) (u:=32)
      (by decide) (l:=1422112) (h:=1468000) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=45875) (t:=47308) (u:=32)
      (by decide) (l:=1468000) (h:=1513856) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=47308) (t:=48742) (u:=32)
      (by decide) (l:=1513856) (h:=1559744) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_3))
      (Bands.prune (j:=0) (k:=0) (s:=48742) (t:=50176) (u:=32)
      (by decide) (l:=1559744) (h:=1605632) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=50176) (t:=51609) (u:=32)
      (by decide) (l:=1605632) (h:=1651488) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_5))
      (Bands.prune (j:=0) (k:=0) (s:=51609) (t:=53043) (u:=32)
      (by decide) (l:=1651488) (h:=1697376) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_6)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=53043) (t:=54476) (u:=32)
      (by decide) (l:=1697376) (h:=1743232) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_7))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=54476) (t:=55910) (u:=32)
      (by decide) (l:=1743232) (h:=1789120) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_8))
      (Bands.prune (j:=0) (k:=0) (s:=55910) (t:=57344) (u:=32)
      (by decide) (l:=1789120) (h:=1835008) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced3 band3_9))))))

theorem wide3 : Bands.Band plus4 minus4 fees4 0 1376256 1835008 :=
  strip3

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
