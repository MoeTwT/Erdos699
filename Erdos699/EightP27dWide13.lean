module

public import Erdos699.EightP27dWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.P27dFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate1264x :
    Bands.exactRates (plus4.take 1264) = true := by
  decide +kernel

private theorem minus4Rate1190x :
    Bands.exactRates (minus4.take 1190) = true := by
  decide +kernel

private theorem reduced13 :
    Fast6.ready (Bands.reduced plus4 minus4 1264 1190)
      (Bands.reduced minus4 plus4 1190 1264) 96117835 13699719640891 1176000 = true := by
  decide +kernel

private theorem band13_0 :
    Fast6.band (Bands.reduced plus4 minus4 1264 1190)
      (Bands.reduced minus4 plus4 1190 1264) fees4
      ((minus4.take 1190).map Term.w).sum 61 24576 6400 7680 96117835 13699719640891 34 1176000 = true := by
  decide +kernel

private theorem band13_1 :
    Fast6.band (Bands.reduced plus4 minus4 1264 1190)
      (Bands.reduced minus4 plus4 1190 1264) fees4
      ((minus4.take 1190).map Term.w).sum 61 24576 7680 8960 96117835 13699719640891 34 1176000 = true := by
  decide +kernel

private theorem band13_2 :
    Fast6.band (Bands.reduced plus4 minus4 1264 1190)
      (Bands.reduced minus4 plus4 1190 1264) fees4
      ((minus4.take 1190).map Term.w).sum 61 24576 8960 10240 96117835 13699719640891 34 1176000 = true := by
  decide +kernel

private theorem band13_3 :
    Fast6.band (Bands.reduced plus4 minus4 1264 1190)
      (Bands.reduced minus4 plus4 1190 1264) fees4
      ((minus4.take 1190).map Term.w).sum 62 24576 10240 11520 96117835 13699719640891 34 1176000 = true := by
  decide +kernel

private theorem band13_4 :
    Fast6.band (Bands.reduced plus4 minus4 1264 1190)
      (Bands.reduced minus4 plus4 1190 1264) fees4
      ((minus4.take 1190).map Term.w).sum 62 24576 11520 12800 96117835 13699719640891 34 1176000 = true := by
  decide +kernel

private theorem strip13 : Bands.Band plus4 minus4 fees4 0 157286400 314572800 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=1264) (k:=1190) (s:=6400) (t:=7680) (u:=24576)
      (by decide) (l:=157286400) (h:=188743680) rfl rfl plus4Rate1264x minus4Rate1190x
      (Fast6.endpoints reduced13 band13_0))
      (Bands.prune (j:=1264) (k:=1190) (s:=7680) (t:=8960) (u:=24576)
      (by decide) (l:=188743680) (h:=220200960) rfl rfl plus4Rate1264x minus4Rate1190x
      (Fast6.endpoints reduced13 band13_1)))
      (Bands.join
      (Bands.prune (j:=1264) (k:=1190) (s:=8960) (t:=10240) (u:=24576)
      (by decide) (l:=220200960) (h:=251658240) rfl rfl plus4Rate1264x minus4Rate1190x
      (Fast6.endpoints reduced13 band13_2))
      (Bands.join
      (Bands.prune (j:=1264) (k:=1190) (s:=10240) (t:=11520) (u:=24576)
      (by decide) (l:=251658240) (h:=283115520) rfl rfl plus4Rate1264x minus4Rate1190x
      (Fast6.endpoints reduced13 band13_3))
      (Bands.prune (j:=1264) (k:=1190) (s:=11520) (t:=12800) (u:=24576)
      (by decide) (l:=283115520) (h:=314572800) rfl rfl plus4Rate1264x minus4Rate1190x
      (Fast6.endpoints reduced13 band13_4)))))

theorem wide13 : Bands.Band plus4 minus4 fees4 0 157286400 314572800 :=
  strip13

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
