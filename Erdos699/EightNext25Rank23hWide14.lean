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

private theorem plus4Rate122x :
    Bands.exactRates (plus4.take 122) = true := by
  decide +kernel

private theorem minus4Rate203x :
    Bands.exactRates (minus4.take 203) = true := by
  decide +kernel

private theorem reduced14 :
    Fast6.ready (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) 464610908 36622511239879 3586198 = true := by
  decide +kernel

private theorem band14_0 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 62 2048 28672 30105 464610908 36622511239879 37 3586198 = true := by
  decide +kernel

private theorem band14_1 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 62 2048 30105 31539 464610908 36622511239879 37 3586198 = true := by
  decide +kernel

private theorem band14_2 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 63 2048 31539 32972 464610908 36622511239879 37 3586198 = true := by
  decide +kernel

private theorem band14_3 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 63 2048 32972 34406 464610908 36622511239879 37 3586198 = true := by
  decide +kernel

private theorem band14_4 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 63 2048 34406 35840 464610908 36622511239879 37 3586198 = true := by
  decide +kernel

private theorem band14_5 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 63 2048 35840 37273 464610908 36622511239879 37 3586198 = true := by
  decide +kernel

private theorem band14_6 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 64 2048 37273 38707 464610908 36622511239879 38 3586198 = true := by
  decide +kernel

private theorem band14_7 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 64 2048 38707 40140 464610908 36622511239879 38 3586198 = true := by
  decide +kernel

private theorem band14_8 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 64 2048 40140 41574 464610908 36622511239879 38 3586198 = true := by
  decide +kernel

private theorem band14_9 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 64 2048 41574 43008 464610908 36622511239879 38 3586198 = true := by
  decide +kernel

private theorem strip14 : Bands.Band plus4 minus4 fees4 0 58720256 88080384 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=122) (k:=203) (s:=28672) (t:=30105) (u:=2048)
      (by decide) (l:=58720256) (h:=61655040) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced14 band14_0))
      (Bands.prune (j:=122) (k:=203) (s:=30105) (t:=31539) (u:=2048)
      (by decide) (l:=61655040) (h:=64591872) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced14 band14_1)))
      (Bands.join
      (Bands.prune (j:=122) (k:=203) (s:=31539) (t:=32972) (u:=2048)
      (by decide) (l:=64591872) (h:=67526656) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced14 band14_2))
      (Bands.join
      (Bands.prune (j:=122) (k:=203) (s:=32972) (t:=34406) (u:=2048)
      (by decide) (l:=67526656) (h:=70463488) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced14 band14_3))
      (Bands.prune (j:=122) (k:=203) (s:=34406) (t:=35840) (u:=2048)
      (by decide) (l:=70463488) (h:=73400320) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced14 band14_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=122) (k:=203) (s:=35840) (t:=37273) (u:=2048)
      (by decide) (l:=73400320) (h:=76335104) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced14 band14_5))
      (Bands.prune (j:=122) (k:=203) (s:=37273) (t:=38707) (u:=2048)
      (by decide) (l:=76335104) (h:=79271936) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced14 band14_6)))
      (Bands.join
      (Bands.prune (j:=122) (k:=203) (s:=38707) (t:=40140) (u:=2048)
      (by decide) (l:=79271936) (h:=82206720) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced14 band14_7))
      (Bands.join
      (Bands.prune (j:=122) (k:=203) (s:=40140) (t:=41574) (u:=2048)
      (by decide) (l:=82206720) (h:=85143552) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced14 band14_8))
      (Bands.prune (j:=122) (k:=203) (s:=41574) (t:=43008) (u:=2048)
      (by decide) (l:=85143552) (h:=88080384) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced14 band14_9))))))

theorem wide14 : Bands.Band plus4 minus4 fees4 0 58720256 88080384 :=
  strip14

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
