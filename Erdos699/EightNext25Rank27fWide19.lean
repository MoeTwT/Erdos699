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

private theorem plus4Rate901x :
    Bands.exactRates (plus4.take 901) = true := by
  decide +kernel

private theorem minus4Rate748x :
    Bands.exactRates (minus4.take 748) = true := by
  decide +kernel

private theorem reduced19 :
    Fast6.ready (Bands.reduced plus4 minus4 901 748)
      (Bands.reduced minus4 plus4 748 901) 164551435 28127134369908 3600000 = true := by
  decide +kernel

private theorem band19_0 :
    Fast6.band (Bands.reduced plus4 minus4 901 748)
      (Bands.reduced minus4 plus4 748 901) fees4
      ((minus4.take 748).map Term.w).sum 65 12288 24576 25941 164551435 28127134369908 37 3600000 = true := by
  decide +kernel

private theorem band19_1 :
    Fast6.band (Bands.reduced plus4 minus4 901 748)
      (Bands.reduced minus4 plus4 748 901) fees4
      ((minus4.take 748).map Term.w).sum 65 12288 25941 27306 164551435 28127134369908 37 3600000 = true := by
  decide +kernel

private theorem band19_2 :
    Fast6.band (Bands.reduced plus4 minus4 901 748)
      (Bands.reduced minus4 plus4 748 901) fees4
      ((minus4.take 748).map Term.w).sum 65 12288 27306 28672 164551435 28127134369908 37 3600000 = true := by
  decide +kernel

private theorem band19_3 :
    Fast6.band (Bands.reduced plus4 minus4 901 748)
      (Bands.reduced minus4 plus4 748 901) fees4
      ((minus4.take 748).map Term.w).sum 65 12288 28672 30037 164551435 28127134369908 37 3600000 = true := by
  decide +kernel

private theorem band19_4 :
    Fast6.band (Bands.reduced plus4 minus4 901 748)
      (Bands.reduced minus4 plus4 748 901) fees4
      ((minus4.take 748).map Term.w).sum 65 12288 30037 31402 164551435 28127134369908 37 3600000 = true := by
  decide +kernel

private theorem band19_5 :
    Fast6.band (Bands.reduced plus4 minus4 901 748)
      (Bands.reduced minus4 plus4 748 901) fees4
      ((minus4.take 748).map Term.w).sum 65 12288 31402 32768 164551435 28127134369908 37 3600000 = true := by
  decide +kernel

private theorem strip19 : Bands.Band plus4 minus4 fees4 0 301989888 402653184 :=
  (Bands.join
      (Bands.join
      (Bands.prune (j:=901) (k:=748) (s:=24576) (t:=25941) (u:=12288)
      (by decide) (l:=301989888) (h:=318763008) rfl rfl plus4Rate901x minus4Rate748x
      (Fast6.endpoints reduced19 band19_0))
      (Bands.join
      (Bands.prune (j:=901) (k:=748) (s:=25941) (t:=27306) (u:=12288)
      (by decide) (l:=318763008) (h:=335536128) rfl rfl plus4Rate901x minus4Rate748x
      (Fast6.endpoints reduced19 band19_1))
      (Bands.prune (j:=901) (k:=748) (s:=27306) (t:=28672) (u:=12288)
      (by decide) (l:=335536128) (h:=352321536) rfl rfl plus4Rate901x minus4Rate748x
      (Fast6.endpoints reduced19 band19_2))))
      (Bands.join
      (Bands.prune (j:=901) (k:=748) (s:=28672) (t:=30037) (u:=12288)
      (by decide) (l:=352321536) (h:=369094656) rfl rfl plus4Rate901x minus4Rate748x
      (Fast6.endpoints reduced19 band19_3))
      (Bands.join
      (Bands.prune (j:=901) (k:=748) (s:=30037) (t:=31402) (u:=12288)
      (by decide) (l:=369094656) (h:=385867776) rfl rfl plus4Rate901x minus4Rate748x
      (Fast6.endpoints reduced19 band19_4))
      (Bands.prune (j:=901) (k:=748) (s:=31402) (t:=32768) (u:=12288)
      (by decide) (l:=385867776) (h:=402653184) rfl rfl plus4Rate901x minus4Rate748x
      (Fast6.endpoints reduced19 band19_5)))))

theorem wide19 : Bands.Band plus4 minus4 fees4 0 301989888 402653184 :=
  strip19

end Erdos699.Peaks.Eight.FourPoint.Next25Rank27fFloor
