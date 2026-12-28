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

private theorem reduced7 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 731546706 36917140067140 3586198 = true := by
  decide +kernel

private theorem band7_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 43008 44441 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band7_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 44441 45875 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band7_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 45875 47308 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band7_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 47308 48742 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band7_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 48742 50176 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band7_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 50176 51609 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band7_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 51609 53043 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band7_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 53043 54476 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band7_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 54476 55910 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band7_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 128 55910 57344 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem strip7 : Bands.Band plus4 minus4 fees4 0 5505024 7340032 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=43008) (t:=44441) (u:=128)
      (by decide) (l:=5505024) (h:=5688448) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_0))
      (Bands.prune (j:=0) (k:=0) (s:=44441) (t:=45875) (u:=128)
      (by decide) (l:=5688448) (h:=5872000) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=45875) (t:=47308) (u:=128)
      (by decide) (l:=5872000) (h:=6055424) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=47308) (t:=48742) (u:=128)
      (by decide) (l:=6055424) (h:=6238976) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_3))
      (Bands.prune (j:=0) (k:=0) (s:=48742) (t:=50176) (u:=128)
      (by decide) (l:=6238976) (h:=6422528) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=50176) (t:=51609) (u:=128)
      (by decide) (l:=6422528) (h:=6605952) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_5))
      (Bands.prune (j:=0) (k:=0) (s:=51609) (t:=53043) (u:=128)
      (by decide) (l:=6605952) (h:=6789504) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_6)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=53043) (t:=54476) (u:=128)
      (by decide) (l:=6789504) (h:=6972928) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_7))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=54476) (t:=55910) (u:=128)
      (by decide) (l:=6972928) (h:=7156480) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_8))
      (Bands.prune (j:=0) (k:=0) (s:=55910) (t:=57344) (u:=128)
      (by decide) (l:=7156480) (h:=7340032) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced7 band7_9))))))

theorem wide7 : Bands.Band plus4 minus4 fees4 0 5505024 7340032 :=
  strip7

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
