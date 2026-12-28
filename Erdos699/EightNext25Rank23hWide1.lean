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

private theorem reduced1 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 731546706 36917140067140 3586198 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 43008 44441 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band1_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 44441 45875 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band1_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 45875 47308 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band1_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 47308 48742 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band1_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 48742 50176 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band1_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 50176 51609 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band1_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 51609 53043 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band1_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 53043 54476 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band1_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 54476 55910 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band1_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 57 16 55910 57344 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem strip1 : Bands.Band plus4 minus4 fees4 0 688128 917504 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=43008) (t:=44441) (u:=16)
      (by decide) (l:=688128) (h:=711056) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_0))
      (Bands.prune (j:=0) (k:=0) (s:=44441) (t:=45875) (u:=16)
      (by decide) (l:=711056) (h:=734000) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=45875) (t:=47308) (u:=16)
      (by decide) (l:=734000) (h:=756928) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=47308) (t:=48742) (u:=16)
      (by decide) (l:=756928) (h:=779872) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_3))
      (Bands.prune (j:=0) (k:=0) (s:=48742) (t:=50176) (u:=16)
      (by decide) (l:=779872) (h:=802816) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=50176) (t:=51609) (u:=16)
      (by decide) (l:=802816) (h:=825744) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_5))
      (Bands.prune (j:=0) (k:=0) (s:=51609) (t:=53043) (u:=16)
      (by decide) (l:=825744) (h:=848688) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_6)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=53043) (t:=54476) (u:=16)
      (by decide) (l:=848688) (h:=871616) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_7))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=54476) (t:=55910) (u:=16)
      (by decide) (l:=871616) (h:=894560) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_8))
      (Bands.prune (j:=0) (k:=0) (s:=55910) (t:=57344) (u:=16)
      (by decide) (l:=894560) (h:=917504) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced1 band1_9))))))

theorem wide1 : Bands.Band plus4 minus4 fees4 0 688128 917504 :=
  strip1

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
