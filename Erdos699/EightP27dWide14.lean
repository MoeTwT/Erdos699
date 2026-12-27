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

private theorem plus4Rate1427x :
    Bands.exactRates (plus4.take 1427) = true := by
  decide +kernel

private theorem minus4Rate1316x :
    Bands.exactRates (minus4.take 1316) = true := by
  decide +kernel

private theorem reduced14 :
    Fast6.ready (Bands.reduced plus4 minus4 1427 1316)
      (Bands.reduced minus4 plus4 1316 1427) 68865865 12880275146639 1176000 = true := by
  decide +kernel

private theorem band14_0 :
    Fast6.band (Bands.reduced plus4 minus4 1427 1316)
      (Bands.reduced minus4 plus4 1316 1427) fees4
      ((minus4.take 1316).map Term.w).sum 62 40960 7680 8960 68865865 12880275146639 34 1176000 = true := by
  decide +kernel

private theorem band14_1 :
    Fast6.band (Bands.reduced plus4 minus4 1427 1316)
      (Bands.reduced minus4 plus4 1316 1427) fees4
      ((minus4.take 1316).map Term.w).sum 62 40960 8960 10240 68865865 12880275146639 34 1176000 = true := by
  decide +kernel

private theorem band14_2 :
    Fast6.band (Bands.reduced plus4 minus4 1427 1316)
      (Bands.reduced minus4 plus4 1316 1427) fees4
      ((minus4.take 1316).map Term.w).sum 62 40960 10240 11520 68865865 12880275146639 34 1176000 = true := by
  decide +kernel

private theorem band14_3 :
    Fast6.band (Bands.reduced plus4 minus4 1427 1316)
      (Bands.reduced minus4 plus4 1316 1427) fees4
      ((minus4.take 1316).map Term.w).sum 62 40960 11520 12800 68865865 12880275146639 34 1176000 = true := by
  decide +kernel

private theorem band14_4 :
    Fast6.band (Bands.reduced plus4 minus4 1427 1316)
      (Bands.reduced minus4 plus4 1316 1427) fees4
      ((minus4.take 1316).map Term.w).sum 63 40960 12800 14080 68865865 12880275146639 34 1176000 = true := by
  decide +kernel

private theorem band14_5 :
    Fast6.band (Bands.reduced plus4 minus4 1427 1316)
      (Bands.reduced minus4 plus4 1316 1427) fees4
      ((minus4.take 1316).map Term.w).sum 64 40960 14080 15360 68865865 12880275146639 35 1176000 = true := by
  decide +kernel

private theorem strip14 : Bands.Band plus4 minus4 fees4 0 314572800 629145600 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=1427) (k:=1316) (s:=7680) (t:=8960) (u:=40960)
      (by decide) (l:=314572800) (h:=367001600) rfl rfl plus4Rate1427x minus4Rate1316x
      (Fast6.endpoints reduced14 band14_0))
      (Bands.join
      (Bands.prune (j:=1427) (k:=1316) (s:=8960) (t:=10240) (u:=40960)
      (by decide) (l:=367001600) (h:=419430400) rfl rfl plus4Rate1427x minus4Rate1316x
      (Fast6.endpoints reduced14 band14_1))
      (Bands.prune (j:=1427) (k:=1316) (s:=10240) (t:=11520) (u:=40960)
      (by decide) (l:=419430400) (h:=471859200) rfl rfl plus4Rate1427x minus4Rate1316x
      (Fast6.endpoints reduced14 band14_2))))
      (Bands.join
      (Bands.prune (j:=1427) (k:=1316) (s:=11520) (t:=12800) (u:=40960)
      (by decide) (l:=471859200) (h:=524288000) rfl rfl plus4Rate1427x minus4Rate1316x
      (Fast6.endpoints reduced14 band14_3))
      (Bands.join
      (Bands.prune (j:=1427) (k:=1316) (s:=12800) (t:=14080) (u:=40960)
      (by decide) (l:=524288000) (h:=576716800) rfl rfl plus4Rate1427x minus4Rate1316x
      (Fast6.endpoints reduced14 band14_4))
      (Bands.prune (j:=1427) (k:=1316) (s:=14080) (t:=15360) (u:=40960)
      (by decide) (l:=576716800) (h:=629145600) rfl rfl plus4Rate1427x minus4Rate1316x
      (Fast6.endpoints reduced14 band14_5)))))

theorem wide14 : Bands.Band plus4 minus4 fees4 0 314572800 629145600 :=
  strip14

end Erdos699.Peaks.Eight.FourPoint.P27dFloor
