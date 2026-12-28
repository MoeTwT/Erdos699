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

private theorem reduced17 :
    Fast6.ready (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) 322001905 36247497243806 3586198 = true := by
  decide +kernel

private theorem band17_0 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 65 4096 43008 44441 322001905 36247497243806 38 3586198 = true := by
  decide +kernel

private theorem band17_1 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 65 4096 44441 45875 322001905 36247497243806 38 3586198 = true := by
  decide +kernel

private theorem band17_2 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 65 4096 45875 47308 322001905 36247497243806 38 3586198 = true := by
  decide +kernel

private theorem band17_3 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 65 4096 47308 48742 322001905 36247497243806 38 3586198 = true := by
  decide +kernel

private theorem band17_4 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 65 4096 48742 50176 322001905 36247497243806 38 3586198 = true := by
  decide +kernel

private theorem band17_5 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 65 4096 50176 51609 322001905 36247497243806 38 3586198 = true := by
  decide +kernel

private theorem band17_6 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 65 4096 51609 53043 322001905 36247497243806 38 3586198 = true := by
  decide +kernel

private theorem band17_7 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 65 4096 53043 54476 322001905 36247497243806 38 3586198 = true := by
  decide +kernel

private theorem band17_8 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 65 4096 54476 55910 322001905 36247497243806 38 3586198 = true := by
  decide +kernel

private theorem band17_9 :
    Fast6.band (Bands.reduced plus4 minus4 411 403)
      (Bands.reduced minus4 plus4 403 411) fees4
      ((minus4.take 403).map Term.w).sum 65 4096 55910 57344 322001905 36247497243806 38 3586198 = true := by
  decide +kernel

private theorem strip17 : Bands.Band plus4 minus4 fees4 0 176160768 234881024 :=
  (Bands.join
      (Bands.join
      (Bands.join
      (Bands.prune (j:=411) (k:=403) (s:=43008) (t:=44441) (u:=4096)
      (by decide) (l:=176160768) (h:=182030336) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced17 band17_0))
      (Bands.prune (j:=411) (k:=403) (s:=44441) (t:=45875) (u:=4096)
      (by decide) (l:=182030336) (h:=187904000) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced17 band17_1)))
      (Bands.join
      (Bands.prune (j:=411) (k:=403) (s:=45875) (t:=47308) (u:=4096)
      (by decide) (l:=187904000) (h:=193773568) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced17 band17_2))
      (Bands.join
      (Bands.prune (j:=411) (k:=403) (s:=47308) (t:=48742) (u:=4096)
      (by decide) (l:=193773568) (h:=199647232) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced17 band17_3))
      (Bands.prune (j:=411) (k:=403) (s:=48742) (t:=50176) (u:=4096)
      (by decide) (l:=199647232) (h:=205520896) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced17 band17_4)))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=411) (k:=403) (s:=50176) (t:=51609) (u:=4096)
      (by decide) (l:=205520896) (h:=211390464) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced17 band17_5))
      (Bands.prune (j:=411) (k:=403) (s:=51609) (t:=53043) (u:=4096)
      (by decide) (l:=211390464) (h:=217264128) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced17 band17_6)))
      (Bands.join
      (Bands.prune (j:=411) (k:=403) (s:=53043) (t:=54476) (u:=4096)
      (by decide) (l:=217264128) (h:=223133696) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced17 band17_7))
      (Bands.join
      (Bands.prune (j:=411) (k:=403) (s:=54476) (t:=55910) (u:=4096)
      (by decide) (l:=223133696) (h:=229007360) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced17 band17_8))
      (Bands.prune (j:=411) (k:=403) (s:=55910) (t:=57344) (u:=4096)
      (by decide) (l:=229007360) (h:=234881024) rfl rfl plus4Rate411x minus4Rate403x
      (Fast6.endpoints reduced17 band17_9))))))

theorem wide17 : Bands.Band plus4 minus4 fees4 0 176160768 234881024 :=
  strip17

end Erdos699.Peaks.Eight.FourPoint.Next25Rank23hFloor
