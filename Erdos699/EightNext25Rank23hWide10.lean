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

private theorem reduced10 :
    Fast6.ready (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) 731546706 36917140067140 3586198 = true := by
  decide +kernel

private theorem band10_0 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 512 28672 30105 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band10_1 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 60 512 30105 31539 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band10_2 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 512 31539 32972 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band10_3 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 512 32972 34406 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band10_4 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 512 34406 35840 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band10_5 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 61 512 35840 37273 731546706 36917140067140 37 3586198 = true := by
  decide +kernel

private theorem band10_6 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 37273 38707 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band10_7 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 38707 40140 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band10_8 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 40140 41574 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem band10_9 :
    Fast6.band (Bands.reduced plus4 minus4 0 0)
      (Bands.reduced minus4 plus4 0 0) fees4
      ((minus4.take 0).map Term.w).sum 62 512 41574 43008 731546706 36917140067140 38 3586198 = true := by
  decide +kernel

private theorem strip10 : Bands.Band plus4 minus4 fees4 0 14680064 22020096 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=28672) (t:=30105) (u:=512)
      (by decide) (l:=14680064) (h:=15413760) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_0))
      (Bands.prune (j:=0) (k:=0) (s:=30105) (t:=31539) (u:=512)
      (by decide) (l:=15413760) (h:=16147968) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_1)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=31539) (t:=32972) (u:=512)
      (by decide) (l:=16147968) (h:=16881664) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_2))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=32972) (t:=34406) (u:=512)
      (by decide) (l:=16881664) (h:=17615872) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_3))
      (Bands.prune (j:=0) (k:=0) (s:=34406) (t:=35840) (u:=512)
      (by decide) (l:=17615872) (h:=18350080) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=35840) (t:=37273) (u:=512)
      (by decide) (l:=18350080) (h:=19083776) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_5))
      (Bands.prune (j:=0) (k:=0) (s:=37273) (t:=38707) (u:=512)
      (by decide) (l:=19083776) (h:=19817984) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_6)))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=38707) (t:=40140) (u:=512)
      (by decide) (l:=19817984) (h:=20551680) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_7))
      (Bands.join
      (Bands.prune (j:=0) (k:=0) (s:=40140) (t:=41574) (u:=512)
      (by decide) (l:=20551680) (h:=21285888) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_8))
      (Bands.prune (j:=0) (k:=0) (s:=41574) (t:=43008) (u:=512)
      (by decide) (l:=21285888) (h:=22020096) rfl rfl plus4Rate0x minus4Rate0x
      (Fast6.endpoints reduced10 band10_9))))))

theorem wide10 : Bands.Band plus4 minus4 fees4 0 14680064 22020096 :=
  strip10

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
