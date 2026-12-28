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

private theorem reduced15 :
    Fast6.ready (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) 464610908 36622511239879 3586198 = true := by
  decide +kernel

private theorem band15_0 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 64 2048 43008 44441 464610908 36622511239879 38 3586198 = true := by
  decide +kernel

private theorem band15_1 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 64 2048 44441 45875 464610908 36622511239879 38 3586198 = true := by
  decide +kernel

private theorem band15_2 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 64 2048 45875 47308 464610908 36622511239879 38 3586198 = true := by
  decide +kernel

private theorem band15_3 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 64 2048 47308 48742 464610908 36622511239879 38 3586198 = true := by
  decide +kernel

private theorem band15_4 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 64 2048 48742 50176 464610908 36622511239879 38 3586198 = true := by
  decide +kernel

private theorem band15_5 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 64 2048 50176 51609 464610908 36622511239879 38 3586198 = true := by
  decide +kernel

private theorem band15_6 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 64 2048 51609 53043 464610908 36622511239879 38 3586198 = true := by
  decide +kernel

private theorem band15_7 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 64 2048 53043 54476 464610908 36622511239879 38 3586198 = true := by
  decide +kernel

private theorem band15_8 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 64 2048 54476 55910 464610908 36622511239879 38 3586198 = true := by
  decide +kernel

private theorem band15_9 :
    Fast6.band (Bands.reduced plus4 minus4 122 203)
      (Bands.reduced minus4 plus4 203 122) fees4
      ((minus4.take 203).map Term.w).sum 64 2048 55910 57344 464610908 36622511239879 38 3586198 = true := by
  decide +kernel

private theorem strip15 : Bands.Band plus4 minus4 fees4 0 88080384 117440512 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=122) (k:=203) (s:=43008) (t:=44441) (u:=2048)
      (by decide) (l:=88080384) (h:=91015168) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced15 band15_0))
      (Bands.prune (j:=122) (k:=203) (s:=44441) (t:=45875) (u:=2048)
      (by decide) (l:=91015168) (h:=93952000) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced15 band15_1)))
      (Bands.join
      (Bands.prune (j:=122) (k:=203) (s:=45875) (t:=47308) (u:=2048)
      (by decide) (l:=93952000) (h:=96886784) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced15 band15_2))
      (Bands.join
      (Bands.prune (j:=122) (k:=203) (s:=47308) (t:=48742) (u:=2048)
      (by decide) (l:=96886784) (h:=99823616) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced15 band15_3))
      (Bands.prune (j:=122) (k:=203) (s:=48742) (t:=50176) (u:=2048)
      (by decide) (l:=99823616) (h:=102760448) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced15 band15_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=122) (k:=203) (s:=50176) (t:=51609) (u:=2048)
      (by decide) (l:=102760448) (h:=105695232) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced15 band15_5))
      (Bands.prune (j:=122) (k:=203) (s:=51609) (t:=53043) (u:=2048)
      (by decide) (l:=105695232) (h:=108632064) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced15 band15_6)))
      (Bands.join
      (Bands.prune (j:=122) (k:=203) (s:=53043) (t:=54476) (u:=2048)
      (by decide) (l:=108632064) (h:=111566848) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced15 band15_7))
      (Bands.join
      (Bands.prune (j:=122) (k:=203) (s:=54476) (t:=55910) (u:=2048)
      (by decide) (l:=111566848) (h:=114503680) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced15 band15_8))
      (Bands.prune (j:=122) (k:=203) (s:=55910) (t:=57344) (u:=2048)
      (by decide) (l:=114503680) (h:=117440512) rfl rfl plus4Rate122x minus4Rate203x
      (Fast6.endpoints reduced15 band15_9))))))

theorem wide15 : Bands.Band plus4 minus4 fees4 0 88080384 117440512 :=
  strip15

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
