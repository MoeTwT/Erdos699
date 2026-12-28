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

private theorem plus4Rate411x :
    Bands.exactRates (plus4.take 411) = true := by
  decide +kernel

private theorem minus4Rate403x :
    Bands.exactRates (minus4.take 403) = true := by
  decide +kernel

private theorem reduced16 :
    Fast6.ready (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) 322001905 36247497243806 3586198 = true := by
  decide +kernel

private theorem band16_0 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 63 4096 28672 30105 322001905 36247497243806 37 3586198 = true := by
  decide +kernel

private theorem band16_1 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 63 4096 30105 31539 322001905 36247497243806 37 3586198 = true := by
  decide +kernel

private theorem band16_2 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 64 4096 31539 32972 322001905 36247497243806 37 3586198 = true := by
  decide +kernel

private theorem band16_3 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 64 4096 32972 34406 322001905 36247497243806 37 3586198 = true := by
  decide +kernel

private theorem band16_4 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 64 4096 34406 35840 322001905 36247497243806 37 3586198 = true := by
  decide +kernel

private theorem band16_5 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 64 4096 35840 37273 322001905 36247497243806 37 3586198 = true := by
  decide +kernel

private theorem band16_6 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 65 4096 37273 38707 322001905 36247497243806 38 3586198 = true := by
  decide +kernel

private theorem band16_7 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 65 4096 38707 40140 322001905 36247497243806 38 3586198 = true := by
  decide +kernel

private theorem band16_8 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 65 4096 40140 41574 322001905 36247497243806 38 3586198 = true := by
  decide +kernel

private theorem band16_9 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 65 4096 41574 43008 322001905 36247497243806 38 3586198 = true := by
  decide +kernel

private theorem strip16 : Bands.Band plus4 minus4 fees4 0 117440512 176160768 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=411) (k:=403) (s:=28672) (t:=30105) (u:=4096)
      (by decide) (l:=117440512) (h:=123310080) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced16 band16_0))
      (Bands.prune (j:=411) (k:=403) (s:=30105) (t:=31539) (u:=4096)
      (by decide) (l:=123310080) (h:=129183744) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced16 band16_1)))
      (Bands.join
      (Bands.prune (j:=411) (k:=403) (s:=31539) (t:=32972) (u:=4096)
      (by decide) (l:=129183744) (h:=135053312) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced16 band16_2))
      (Bands.join
      (Bands.prune (j:=411) (k:=403) (s:=32972) (t:=34406) (u:=4096)
      (by decide) (l:=135053312) (h:=140926976) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced16 band16_3))
      (Bands.prune (j:=411) (k:=403) (s:=34406) (t:=35840) (u:=4096)
      (by decide) (l:=140926976) (h:=146800640) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced16 band16_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=411) (k:=403) (s:=35840) (t:=37273) (u:=4096)
      (by decide) (l:=146800640) (h:=152670208) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced16 band16_5))
      (Bands.prune (j:=411) (k:=403) (s:=37273) (t:=38707) (u:=4096)
      (by decide) (l:=152670208) (h:=158543872) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced16 band16_6)))
      (Bands.join
      (Bands.prune (j:=411) (k:=403) (s:=38707) (t:=40140) (u:=4096)
      (by decide) (l:=158543872) (h:=164413440) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced16 band16_7))
      (Bands.join
      (Bands.prune (j:=411) (k:=403) (s:=40140) (t:=41574) (u:=4096)
      (by decide) (l:=164413440) (h:=170287104) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced16 band16_8))
      (Bands.prune (j:=411) (k:=403) (s:=41574) (t:=43008) (u:=4096)
      (by decide) (l:=170287104) (h:=176160768) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced16 band16_9))))))

theorem wide16 : Bands.Band plus4 minus4 fees4 0 117440512 176160768 :=
  strip16

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
