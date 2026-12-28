module

public import Erdos699.EightNext25Rank23gWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate153x :
    Bands.exactRates (plus4.take 153) = true := by
  decide +kernel

private theorem minus4Rate284x :
    Bands.exactRates (minus4.take 284) = true := by
  decide +kernel

private theorem reduced15 :
    Fast6.ready (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) 426065850 32141835247823 3600000 = true := by
  decide +kernel

private theorem band15_0 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 64 2048 36864 38229 426065850 32141835247823 38 3600000 = true := by
  decide +kernel

private theorem band15_1 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 64 2048 38229 39594 426065850 32141835247823 38 3600000 = true := by
  decide +kernel

private theorem band15_2 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 64 2048 39594 40960 426065850 32141835247823 38 3600000 = true := by
  decide +kernel

private theorem band15_3 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 64 2048 40960 42325 426065850 32141835247823 38 3600000 = true := by
  decide +kernel

private theorem band15_4 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 64 2048 42325 43690 426065850 32141835247823 38 3600000 = true := by
  decide +kernel

private theorem band15_5 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 64 2048 43690 45056 426065850 32141835247823 38 3600000 = true := by
  decide +kernel

private theorem band15_6 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 64 2048 45056 46421 426065850 32141835247823 38 3600000 = true := by
  decide +kernel

private theorem band15_7 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 64 2048 46421 47786 426065850 32141835247823 38 3600000 = true := by
  decide +kernel

private theorem band15_8 :
    Fast6.band (Bands.reduced plus4 minus4 153 284)
      (Bands.reduced minus4 plus4 284 153) fees4
      ((minus4.take 284).map Term.w).sum 64 2048 47786 49152 426065850 32141835247823 38 3600000 = true := by
  decide +kernel

private theorem strip15 : Bands.Band plus4 minus4 fees4 0 75497472 100663296 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=153) (k:=284) (s:=36864) (t:=38229) (u:=2048)
      (by decide) (l:=75497472) (h:=78292992) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced15 band15_0))
      (Bands.prune (j:=153) (k:=284) (s:=38229) (t:=39594) (u:=2048)
      (by decide) (l:=78292992) (h:=81088512) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced15 band15_1)))
      (Bands.join
      (Bands.prune (j:=153) (k:=284) (s:=39594) (t:=40960) (u:=2048)
      (by decide) (l:=81088512) (h:=83886080) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced15 band15_2))
      (Bands.prune (j:=153) (k:=284) (s:=40960) (t:=42325) (u:=2048)
      (by decide) (l:=83886080) (h:=86681600) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced15 band15_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=153) (k:=284) (s:=42325) (t:=43690) (u:=2048)
      (by decide) (l:=86681600) (h:=89477120) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced15 band15_4))
      (Bands.prune (j:=153) (k:=284) (s:=43690) (t:=45056) (u:=2048)
      (by decide) (l:=89477120) (h:=92274688) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced15 band15_5)))
      (Bands.join
      (Bands.prune (j:=153) (k:=284) (s:=45056) (t:=46421) (u:=2048)
      (by decide) (l:=92274688) (h:=95070208) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced15 band15_6))
      (Bands.join
      (Bands.prune (j:=153) (k:=284) (s:=46421) (t:=47786) (u:=2048)
      (by decide) (l:=95070208) (h:=97865728) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced15 band15_7))
      (Bands.prune (j:=153) (k:=284) (s:=47786) (t:=49152) (u:=2048)
      (by decide) (l:=97865728) (h:=100663296) rfl rfl plus4Rate153x minus4Rate284x
      (Fast6.endpoints reduced15 band15_8))))))

theorem wide15 : Bands.Band plus4 minus4 fees4 0 75497472 100663296 :=
  strip15

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
