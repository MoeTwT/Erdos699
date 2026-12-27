module

public import Erdos699.EightP23eWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P23eFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate1512x :
    Bands.exactRates (plus4.take 1512) = true := by
  decide +kernel

private theorem minus4Rate1341x :
    Bands.exactRates (minus4.take 1341) = true := by
  decide +kernel

private theorem reduced13 :
    Fast6.ready (Bands.reduced plus4 minus4 1512 1341)
      (Bands.reduced minus4 plus4 1341 1512) 42944760 10159093415816 1159842 = true := by
  decide +kernel

private theorem band13_0 :
    Fast6.band (Bands.reduced plus4 minus4 1512 1341)
      (Bands.reduced minus4 plus4 1341 1512) fees4
      ((minus4.take 1341).map Term.w).sum 61 65536 4800 6000 42944760 10159093415816 33 1159842 = true := by
  decide +kernel

private theorem band13_1 :
    Fast6.band (Bands.reduced plus4 minus4 1512 1341)
      (Bands.reduced minus4 plus4 1341 1512) fees4
      ((minus4.take 1341).map Term.w).sum 61 65536 6000 7200 42944760 10159093415816 33 1159842 = true := by
  decide +kernel

private theorem band13_2 :
    Fast6.band (Bands.reduced plus4 minus4 1512 1341)
      (Bands.reduced minus4 plus4 1341 1512) fees4
      ((minus4.take 1341).map Term.w).sum 63 65536 7200 8400 42944760 10159093415816 34 1159842 = true := by
  decide +kernel

private theorem band13_3 :
    Fast6.band (Bands.reduced plus4 minus4 1512 1341)
      (Bands.reduced minus4 plus4 1341 1512) fees4
      ((minus4.take 1341).map Term.w).sum 63 65536 8400 9600 42944760 10159093415816 34 1159842 = true := by
  decide +kernel

private theorem strip13 : Bands.Band plus4 minus4 fees4 0 314572800 629145600 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=1512) (k:=1341) (s:=4800) (t:=6000) (u:=65536)
      (by decide) (l:=314572800) (h:=393216000) rfl rfl plus4Rate1512x minus4Rate1341x
      (Fast6.endpoints reduced13 band13_0))
      (Bands.prune (j:=1512) (k:=1341) (s:=6000) (t:=7200) (u:=65536)
      (by decide) (l:=393216000) (h:=471859200) rfl rfl plus4Rate1512x minus4Rate1341x
      (Fast6.endpoints reduced13 band13_1)))
      (Bands.join
      (Bands.prune (j:=1512) (k:=1341) (s:=7200) (t:=8400) (u:=65536)
      (by decide) (l:=471859200) (h:=550502400) rfl rfl plus4Rate1512x minus4Rate1341x
      (Fast6.endpoints reduced13 band13_2))
      (Bands.prune (j:=1512) (k:=1341) (s:=8400) (t:=9600) (u:=65536)
      (by decide) (l:=550502400) (h:=629145600) rfl rfl plus4Rate1512x minus4Rate1341x
      (Fast6.endpoints reduced13 band13_3))))

theorem wide13 : Bands.Band plus4 minus4 fees4 0 314572800 629145600 :=
  strip13

end Erdos699.Peaks.Eight.FourPoint.P23eFloor
