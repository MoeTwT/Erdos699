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

private theorem reduced11 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 731546706 36917140067140 3586198 = true := by
  decide +kernel

private theorem band11_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 43008 44441 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band11_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 44441 45875 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band11_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 45875 47308 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band11_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 47308 48742 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band11_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 48742 50176 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band11_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 50176 51609 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band11_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 51609 53043 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band11_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 53043 54476 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band11_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 54476 55910 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band11_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 55910 57344 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem strip11 : Bands.Band plus4 minus4 fees4 0 22020096 29360128 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=43008) (t:=44441) (u:=512)
      (by decide) (l:=22020096) (h:=22753792) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_0))
      (Bands.prune (j:=0) (k:=0) (s:=44441) (t:=45875) (u:=512)
      (by decide) (l:=22753792) (h:=23488000) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=45875) (t:=47308) (u:=512)
      (by decide) (l:=23488000) (h:=24221696) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=47308) (t:=48742) (u:=512)
      (by decide) (l:=24221696) (h:=24955904) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_3))
      (Bands.prune (j:=0) (k:=0) (s:=48742) (t:=50176) (u:=512)
      (by decide) (l:=24955904) (h:=25690112) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=50176) (t:=51609) (u:=512)
      (by decide) (l:=25690112) (h:=26423808) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_5))
      (Bands.prune (j:=0) (k:=0) (s:=51609) (t:=53043) (u:=512)
      (by decide) (l:=26423808) (h:=27158016) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_6)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=53043) (t:=54476) (u:=512)
      (by decide) (l:=27158016) (h:=27891712) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_7))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=54476) (t:=55910) (u:=512)
      (by decide) (l:=27891712) (h:=28625920) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_8))
      (Bands.prune (j:=0) (k:=0) (s:=55910) (t:=57344) (u:=512)
      (by decide) (l:=28625920) (h:=29360128) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced11 band11_9))))))

theorem wide11 : Bands.Band plus4 minus4 fees4 0 22020096 29360128 :=
  strip11

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
