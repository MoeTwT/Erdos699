module

public import Erdos699.EightNext25Rank25bWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate145x :
    Bands.exactRates (plus4.take 145) = true := by
  decide +kernel

private theorem minus4Rate209x :
    Bands.exactRates (minus4.take 209) = true := by
  decide +kernel

private theorem reduced8 :
    Fast6.ready (Bands.reduced plus4 minus4 145 209)
      (Bands.reduced minus4 plus4 209 145) 812967783 44043614222722 1176000 = true := by
  decide +kernel

private theorem band8_0 :
    Fast6.band (Bands.reduced plus4 minus4 145 209)
      (Bands.reduced minus4 plus4 209 145) fees4
      ((minus4.take 209).map Term.w).sum 58 4096 6144 7372 812967783 44043614222722 34 1176000 = true := by
  decide +kernel

private theorem band8_1 :
    Fast6.band (Bands.reduced plus4 minus4 145 209)
      (Bands.reduced minus4 plus4 209 145) fees4
      ((minus4.take 209).map Term.w).sum 59 4096 7372 8601 812967783 44043614222722 34 1176000 = true := by
  decide +kernel

private theorem band8_2 :
    Fast6.band (Bands.reduced plus4 minus4 145 209)
      (Bands.reduced minus4 plus4 209 145) fees4
      ((minus4.take 209).map Term.w).sum 59 4096 8601 9830 812967783 44043614222722 34 1176000 = true := by
  decide +kernel

private theorem band8_3 :
    Fast6.band (Bands.reduced plus4 minus4 145 209)
      (Bands.reduced minus4 plus4 209 145) fees4
      ((minus4.take 209).map Term.w).sum 59 4096 9830 11059 812967783 44043614222722 34 1176000 = true := by
  decide +kernel

private theorem band8_4 :
    Fast6.band (Bands.reduced plus4 minus4 145 209)
      (Bands.reduced minus4 plus4 209 145) fees4
      ((minus4.take 209).map Term.w).sum 59 4096 11059 12288 812967783 44043614222722 34 1176000 = true := by
  decide +kernel

private theorem strip8 : Bands.Band plus4 minus4 fees4 0 25165824 50331648 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=145) (k:=209) (s:=6144) (t:=7372) (u:=4096)
      (by decide) (l:=25165824) (h:=30195712) rfl rfl plus4Rate145x minus4Rate209x
      (Fast6.endpoints reduced8 band8_0))
      (Bands.prune (j:=145) (k:=209) (s:=7372) (t:=8601) (u:=4096)
      (by decide) (l:=30195712) (h:=35229696) rfl rfl plus4Rate145x minus4Rate209x
      (Fast6.endpoints reduced8 band8_1)))
      (Bands.join
      (Bands.prune (j:=145) (k:=209) (s:=8601) (t:=9830) (u:=4096)
      (by decide) (l:=35229696) (h:=40263680) rfl rfl plus4Rate145x minus4Rate209x
      (Fast6.endpoints reduced8 band8_2))
      (Bands.join
      (Bands.prune (j:=145) (k:=209) (s:=9830) (t:=11059) (u:=4096)
      (by decide) (l:=40263680) (h:=45297664) rfl rfl plus4Rate145x minus4Rate209x
      (Fast6.endpoints reduced8 band8_3))
      (Bands.prune (j:=145) (k:=209) (s:=11059) (t:=12288) (u:=4096)
      (by decide) (l:=45297664) (h:=50331648) rfl rfl plus4Rate145x minus4Rate209x
      (Fast6.endpoints reduced8 band8_4)))))

theorem wide8 : Bands.Band plus4 minus4 fees4 0 25165824 50331648 :=
  strip8

end Erdos699.Peaks.Eight.FourPoint.Next25Rank25bFloor
