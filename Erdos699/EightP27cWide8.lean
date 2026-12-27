module

public import Erdos699.EightP27cWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27cFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate363x :
    Bands.exactRates (plus4.take 363) = true := by
  decide +kernel

private theorem minus4Rate380x :
    Bands.exactRates (minus4.take 380) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 363 380)
      (Bands.reduced minus4 plus4 380 363) 537452518 27792741909075 1176000 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 363 380)
      (Bands.reduced minus4 plus4 380 363) fees4
      ((minus4.take 380).map Term.w).sum 59 4096 9600 10971 537452518 27792741909075 34 1176000 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 363 380)
      (Bands.reduced minus4 plus4 380 363) fees4
      ((minus4.take 380).map Term.w).sum 59 4096 10971 12342 537452518 27792741909075 34 1176000 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 363 380)
      (Bands.reduced minus4 plus4 380 363) fees4
      ((minus4.take 380).map Term.w).sum 59 4096 12342 13714 537452518 27792741909075 34 1176000 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 363 380)
      (Bands.reduced minus4 plus4 380 363) fees4
      ((minus4.take 380).map Term.w).sum 60 4096 13714 15085 537452518 27792741909075 35 1176000 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 363 380)
      (Bands.reduced minus4 plus4 380 363) fees4
      ((minus4.take 380).map Term.w).sum 61 4096 15085 16457 537452518 27792741909075 35 1176000 = true := by
  decide +kernel

private theorem band8_5 :
    Fast6.band (Bands.reduced plus4 minus4 363 380)
      (Bands.reduced minus4 plus4 380 363) fees4
      ((minus4.take 380).map Term.w).sum 61 4096 16457 17828 537452518 27792741909075 35 1176000 = true := by
  decide +kernel

private theorem band8_6 :
    Fast6.band (Bands.reduced plus4 minus4 363 380)
      (Bands.reduced minus4 plus4 380 363) fees4
      ((minus4.take 380).map Term.w).sum 61 4096 17828 19200 537452518 27792741909075 35 1176000 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 39321600 78643200 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=363) (k:=380) (s:=9600) (t:=10971) (u:=4096)
      (by decide) (l:=39321600) (h:=44937216) rfl rfl plus4Rate363x minus4Rate380x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.join
      (Bands.prune (j:=363) (k:=380) (s:=10971) (t:=12342) (u:=4096)
      (by decide) (l:=44937216) (h:=50552832) rfl rfl plus4Rate363x minus4Rate380x
      (Fast6.endpoints reduced8 band8_1))
      (Bands.prune (j:=363) (k:=380) (s:=12342) (t:=13714) (u:=4096)
      (by decide) (l:=50552832) (h:=56172544) rfl rfl plus4Rate363x minus4Rate380x
      (Fast6.endpoints reduced8 band8_2))))
      (Bands.join
      (Bands.join
      (Bands.prune (j:=363) (k:=380) (s:=13714) (t:=15085) (u:=4096)
      (by decide) (l:=56172544) (h:=61788160) rfl rfl plus4Rate363x minus4Rate380x
      (Fast6.endpoints reduced8 band8_3))
      (Bands.prune (j:=363) (k:=380) (s:=15085) (t:=16457) (u:=4096)
      (by decide) (l:=61788160) (h:=67407872) rfl rfl plus4Rate363x minus4Rate380x
      (Fast6.endpoints reduced8 band8_4)))
      (Bands.join
      (Bands.prune (j:=363) (k:=380) (s:=16457) (t:=17828) (u:=4096)
      (by decide) (l:=67407872) (h:=73023488) rfl rfl plus4Rate363x minus4Rate380x
      (Fast6.endpoints reduced8 band8_5))
      (Bands.prune (j:=363) (k:=380) (s:=17828) (t:=19200) (u:=4096)
      (by decide) (l:=73023488) (h:=78643200) rfl rfl plus4Rate363x minus4Rate380x
      (Fast6.endpoints reduced8 band8_6)))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 39321600 78643200 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.P27cFloor
