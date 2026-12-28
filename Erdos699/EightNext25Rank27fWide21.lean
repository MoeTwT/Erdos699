module

public import Erdos699.EightNext25Rank27fWeights

/-!
# Coarse estimates after the last exact sample
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
open Erdos699.Seven.Analytic Floor

set_option Elab.async false
set_option maxHeartbeats 110000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1000000000

private theorem plus4Rate1184x :
    Bands.exactRates (plus4.take 1184) = true := by
  decide +kernel

private theorem minus4Rate1101x :
    Bands.exactRates (minus4.take 1101) = true := by
  decide +kernel

private theorem reduced21 :
    Fast6.ready (Bands.reduced plus4 minus4 1184 1101)
      (Bands.reduced minus4 plus4 1101 1184) 108911116 27354625249384 3600000 = true := by
  decide +kernel

private theorem band21_0 :
    Fast6.band (Bands.reduced plus4 minus4 1184 1101)
      (Bands.reduced minus4 plus4 1101 1184) fees4
      ((minus4.take 1101).map Term.w).sum 66 24576 24576 25941 108911116 27354625249384 37 3600000 = true := by
  decide +kernel

private theorem band21_1 :
    Fast6.band (Bands.reduced plus4 minus4 1184 1101)
      (Bands.reduced minus4 plus4 1101 1184) fees4
      ((minus4.take 1101).map Term.w).sum 66 24576 25941 27306 108911116 27354625249384 37 3600000 = true := by
  decide +kernel

private theorem band21_2 :
    Fast6.band (Bands.reduced plus4 minus4 1184 1101)
      (Bands.reduced minus4 plus4 1101 1184) fees4
      ((minus4.take 1101).map Term.w).sum 66 24576 27306 28672 108911116 27354625249384 37 3600000 = true := by
  decide +kernel

private theorem band21_3 :
    Fast6.band (Bands.reduced plus4 minus4 1184 1101)
      (Bands.reduced minus4 plus4 1101 1184) fees4
      ((minus4.take 1101).map Term.w).sum 66 24576 28672 30037 108911116 27354625249384 37 3600000 = true := by
  decide +kernel

private theorem band21_4 :
    Fast6.band (Bands.reduced plus4 minus4 1184 1101)
      (Bands.reduced minus4 plus4 1101 1184) fees4
      ((minus4.take 1101).map Term.w).sum 66 24576 30037 31402 108911116 27354625249384 37 3600000 = true := by
  decide +kernel

private theorem band21_5 :
    Fast6.band (Bands.reduced plus4 minus4 1184 1101)
      (Bands.reduced minus4 plus4 1101 1184) fees4
      ((minus4.take 1101).map Term.w).sum 66 24576 31402 32768 108911116 27354625249384 37 3600000 = true := by
  decide +kernel

private theorem strip21 : Bands.Band plus4 minus4 fees4 0 603979776 805306368 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=1184) (k:=1101) (s:=24576) (t:=25941) (u:=24576)
      (by decide) (l:=603979776) (h:=637526016) rfl rfl plus4Rate1184x minus4Rate1101x
      (Fast6.endpoints reduced21 band21_0))
      (Bands.join
      (Bands.prune (j:=1184) (k:=1101) (s:=25941) (t:=27306) (u:=24576)
      (by decide) (l:=637526016) (h:=671072256) rfl rfl plus4Rate1184x minus4Rate1101x
      (Fast6.endpoints reduced21 band21_1))
      (Bands.prune (j:=1184) (k:=1101) (s:=27306) (t:=28672) (u:=24576)
      (by decide) (l:=671072256) (h:=704643072) rfl rfl plus4Rate1184x minus4Rate1101x
      (Fast6.endpoints reduced21 band21_2))))
      (Bands.join
      (Bands.prune (j:=1184) (k:=1101) (s:=28672) (t:=30037) (u:=24576)
      (by decide) (l:=704643072) (h:=738189312) rfl rfl plus4Rate1184x minus4Rate1101x
      (Fast6.endpoints reduced21 band21_3))
      (Bands.join
      (Bands.prune (j:=1184) (k:=1101) (s:=30037) (t:=31402) (u:=24576)
      (by decide) (l:=738189312) (h:=771735552) rfl rfl plus4Rate1184x minus4Rate1101x
      (Fast6.endpoints reduced21 band21_4))
      (Bands.prune (j:=1184) (k:=1101) (s:=31402) (t:=32768) (u:=24576)
      (by decide) (l:=771735552) (h:=805306368) rfl rfl plus4Rate1184x minus4Rate1101x
      (Fast6.endpoints reduced21 band21_5)))))

theorem wide21 : Bands.Band plus4 minus4 fees4 0 603979776 805306368 :=
  strip21

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
