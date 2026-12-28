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

private theorem reduced5 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 731546706 36917140067140 3586198 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 64 43008 44441 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band5_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 64 44441 45875 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band5_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 64 45875 47308 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band5_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 64 47308 48742 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band5_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 64 48742 50176 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band5_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 64 50176 51609 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band5_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 64 51609 53043 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band5_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 64 53043 54476 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band5_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 64 54476 55910 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band5_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 59 64 55910 57344 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem strip5 : Bands.Band plus4 minus4 fees4 0 2752512 3670016 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=43008) (t:=44441) (u:=64)
      (by decide) (l:=2752512) (h:=2844224) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_0))
      (Bands.prune (j:=0) (k:=0) (s:=44441) (t:=45875) (u:=64)
      (by decide) (l:=2844224) (h:=2936000) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=45875) (t:=47308) (u:=64)
      (by decide) (l:=2936000) (h:=3027712) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=47308) (t:=48742) (u:=64)
      (by decide) (l:=3027712) (h:=3119488) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_3))
      (Bands.prune (j:=0) (k:=0) (s:=48742) (t:=50176) (u:=64)
      (by decide) (l:=3119488) (h:=3211264) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=50176) (t:=51609) (u:=64)
      (by decide) (l:=3211264) (h:=3302976) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_5))
      (Bands.prune (j:=0) (k:=0) (s:=51609) (t:=53043) (u:=64)
      (by decide) (l:=3302976) (h:=3394752) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_6)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=53043) (t:=54476) (u:=64)
      (by decide) (l:=3394752) (h:=3486464) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_7))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=54476) (t:=55910) (u:=64)
      (by decide) (l:=3486464) (h:=3578240) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_8))
      (Bands.prune (j:=0) (k:=0) (s:=55910) (t:=57344) (u:=64)
      (by decide) (l:=3578240) (h:=3670016) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced5 band5_9))))))

theorem wide5 : Bands.Band plus4 minus4 fees4 0 2752512 3670016 :=
  strip5

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
