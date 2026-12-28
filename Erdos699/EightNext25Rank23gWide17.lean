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

private theorem plus4Rate532x :
    Bands.exactRates (plus4.take 532) = true := by
  decide +kernel

private theorem minus4Rate560x :
    Bands.exactRates (minus4.take 560) = true := by
  decide +kernel

private theorem reduced17 :
    Fast6.ready (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) 283612508 31760035586797 3600000 = true := by
  decide +kernel

private theorem band17_0 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 65 4096 36864 38229 283612508 31760035586797 38 3600000 = true := by
  decide +kernel

private theorem band17_1 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 65 4096 38229 39594 283612508 31760035586797 38 3600000 = true := by
  decide +kernel

private theorem band17_2 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 65 4096 39594 40960 283612508 31760035586797 38 3600000 = true := by
  decide +kernel

private theorem band17_3 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 65 4096 40960 42325 283612508 31760035586797 38 3600000 = true := by
  decide +kernel

private theorem band17_4 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 65 4096 42325 43690 283612508 31760035586797 38 3600000 = true := by
  decide +kernel

private theorem band17_5 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 65 4096 43690 45056 283612508 31760035586797 38 3600000 = true := by
  decide +kernel

private theorem band17_6 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 65 4096 45056 46421 283612508 31760035586797 38 3600000 = true := by
  decide +kernel

private theorem band17_7 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 65 4096 46421 47786 283612508 31760035586797 38 3600000 = true := by
  decide +kernel

private theorem band17_8 :
    Fast6.band (Bands.reduced plus4 minus4 532 560)
      (Bands.reduced minus4 plus4 560 532) fees4
      ((minus4.take 560).map Term.w).sum 65 4096 47786 49152 283612508 31760035586797 38 3600000 = true := by
  decide +kernel

private theorem strip17 : Bands.Band plus4 minus4 fees4 0 150994944 201326592 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=532) (k:=560) (s:=36864) (t:=38229) (u:=4096)
      (by decide) (l:=150994944) (h:=156585984) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced17 band17_0))
      (Bands.prune (j:=532) (k:=560) (s:=38229) (t:=39594) (u:=4096)
      (by decide) (l:=156585984) (h:=162177024) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced17 band17_1)))
      (Bands.join
      (Bands.prune (j:=532) (k:=560) (s:=39594) (t:=40960) (u:=4096)
      (by decide) (l:=162177024) (h:=167772160) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced17 band17_2))
      (Bands.prune (j:=532) (k:=560) (s:=40960) (t:=42325) (u:=4096)
      (by decide) (l:=167772160) (h:=173363200) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced17 band17_3))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=532) (k:=560) (s:=42325) (t:=43690) (u:=4096)
      (by decide) (l:=173363200) (h:=178954240) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced17 band17_4))
      (Bands.prune (j:=532) (k:=560) (s:=43690) (t:=45056) (u:=4096)
      (by decide) (l:=178954240) (h:=184549376) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced17 band17_5)))
      (Bands.join
      (Bands.prune (j:=532) (k:=560) (s:=45056) (t:=46421) (u:=4096)
      (by decide) (l:=184549376) (h:=190140416) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced17 band17_6))
      (Bands.join
      (Bands.prune (j:=532) (k:=560) (s:=46421) (t:=47786) (u:=4096)
      (by decide) (l:=190140416) (h:=195731456) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced17 band17_7))
      (Bands.prune (j:=532) (k:=560) (s:=47786) (t:=49152) (u:=4096)
      (by decide) (l:=195731456) (h:=201326592) rfl rfl plus4Rate532x minus4Rate560x
      (Fast6.endpoints reduced17 band17_8))))))

theorem wide17 : Bands.Band plus4 minus4 fees4 0 150994944 201326592 :=
  strip17

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23gFloor
